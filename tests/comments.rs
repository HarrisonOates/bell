// Copyright 2026 Harrison Oates
// SPDX-License-Identifier: Apache-2.0

// `;` starts a comment that runs to the end of its line wherever it appears,
// including directly after `(`, where Bell spells an empty condition `(and)`.

use bell::{Options, Profile, Report, Status, validate};

fn check(d: &str, p: &str, s: &str) -> Report {
    validate(
        d,
        p,
        s,
        &Options {
            profile: Profile::Hddl11,
            ..Options::default()
        },
    )
}
fn status(d: &str, p: &str, s: &str, expected: Status) -> Report {
    let report = check(d, p, s);
    assert_eq!(report.status, expected, "{:#?}", report);
    report
}

// The Ultralight-Cockpit (IPC 2023) shape: an empty precondition whose
// elements are all commented out.
const REPRO_DOMAIN: &str = "(define (domain t) (:requirements :hierarchy)
 (:predicates (p))
 (:task root :parameters ())
 (:method m :parameters () :task (root) :subtasks (and (x (a))))
 (:action a :parameters () :precondition (;and
 ;(p)
 )
 :effect ()))
";
const REPRO_PROBLEM: &str =
    "(define (problem q) (:domain t) (:htn :parameters () :subtasks (and (r (root)))) (:init))
";
const REPRO_PLAN: &str = "(define (plan x) (:domain t) (:problem q) (:decomposition (:root :subtasks (and (r (root)))) (r (root) :method (m) :subtasks (and (x (a))))) (:htn :ordered-tasks (and (x (a)))))
";

#[test]
fn reported_reproduction_is_valid() {
    status(REPRO_DOMAIN, REPRO_PROBLEM, REPRO_PLAN, Status::Valid);
    // and it means the same as the uncommented empty precondition
    let plain = REPRO_DOMAIN.replace("(;and\n ;(p)\n )", "()");
    assert!(plain.contains(":precondition ()"));
    status(&plain, REPRO_PROBLEM, REPRO_PLAN, Status::Valid);
}

#[test]
fn comment_right_after_paren_in_empty_conditions() {
    // action, method and goal conditions; the comment holds parentheses
    for (old, new) in [
        (":precondition (;and", ":precondition (;)"),
        (":precondition (;and", ":precondition (;("),
        (":precondition (;and", ":precondition (;(p))"),
        (":precondition (;and", ":precondition (and (;nested\n)"),
    ] {
        let domain = REPRO_DOMAIN.replace(old, new);
        status(&domain, REPRO_PROBLEM, REPRO_PLAN, Status::Valid);
    }
    let domain = REPRO_DOMAIN
        .replace(
            ":requirements :hierarchy",
            ":requirements :hierarchy :method-preconditions",
        )
        .replace(
            ":task (root) :subtasks",
            ":task (root) :precondition (;(p)\n) :subtasks",
        );
    status(&domain, REPRO_PROBLEM, REPRO_PLAN, Status::Valid);
    let problem = REPRO_PROBLEM.replace("(:init))", "(:init) (:goal (;(p)\n)))");
    status(REPRO_DOMAIN, &problem, REPRO_PLAN, Status::Valid);
}

const DOMAIN: &str = "(define (domain d) (:requirements :hierarchy :typing :method-preconditions)
 (:types place) (:predicates (at ?x - place))
 (:task travel :parameters (?to - place))
 (:method route :parameters (?from ?to - place) :task (travel ?to)
   :precondition (at ?from) :subtasks (step (move ?from ?to)))
 (:action move :parameters (?from ?to - place) :precondition (at ?from)
   :effect (and (not (at ?from)) (at ?to))))";
const PROBLEM: &str = "(define (problem p) (:domain d) (:objects a b - place)
 (:htn :ordered-subtasks (travel b)) (:init (at a)) (:goal (at b)))";
const PLAN: &str = "(define (plan s) (:domain d) (:problem p)
 (:decomposition (:root :subtasks (r (travel b)))
   (r (travel b) :method (route a b) :subtasks (x (move a b))))
 (:htn :ordered-tasks (x (move a b))))";

// Each comment placement, applied in turn to the domain, problem and plan.
fn placements(source: &str) -> Vec<(&'static str, String)> {
    let after_open = source.replacen('(', "(;after (open)\n", 2);
    let before_close = source.replace("))", ") ;before ) close\n)");
    let own_line = source.replacen(" (", "\n ; own line (x)\n (", 3);
    let at_eof = format!("{source} ; end (no newline");
    let mut parens = source.replacen('(', "(;(\n", 1);
    parens = parens.replace("))", ") ;)\n)");
    vec![
        ("after (", after_open),
        ("before )", before_close),
        ("own line", own_line),
        ("end of file", at_eof),
        ("parentheses", parens),
    ]
}

#[test]
fn comments_are_ignored_in_domain_problem_and_plan() {
    status(DOMAIN, PROBLEM, PLAN, Status::Valid);
    for (name, domain) in placements(DOMAIN) {
        let r = check(&domain, PROBLEM, PLAN);
        assert_eq!(r.status, Status::Valid, "domain, {name}:\n{domain}\n{r:#?}");
    }
    for (name, problem) in placements(PROBLEM) {
        let r = check(DOMAIN, &problem, PLAN);
        assert_eq!(
            r.status,
            Status::Valid,
            "problem, {name}:\n{problem}\n{r:#?}"
        );
    }
    for (name, plan) in placements(PLAN) {
        let r = check(DOMAIN, PROBLEM, &plan);
        assert_eq!(r.status, Status::Valid, "plan, {name}:\n{plan}\n{r:#?}");
    }
}

#[test]
fn every_file_commented_at_once() {
    let all = |s: &str| {
        let s = s.replacen('(', "(;after (open)\n", 2);
        let s = s.replace("))", ") ;before ) close\n)");
        format!("; header (\n{s}\n; own line )\n;eof without newline")
    };
    status(&all(DOMAIN), &all(PROBLEM), &all(PLAN), Status::Valid);
    status(
        &all(REPRO_DOMAIN),
        &all(REPRO_PROBLEM),
        &all(REPRO_PLAN),
        Status::Valid,
    );
}

#[test]
fn locations_after_an_empty_condition_are_unshifted() {
    // the unknown predicate follows an empty precondition on the same line
    let domain = REPRO_DOMAIN.replace(
        ":precondition (;and\n ;(p)\n )\n :effect ()",
        ":precondition () :effect (q)",
    );
    let r = status(&domain, REPRO_PROBLEM, REPRO_PLAN, Status::InputError);
    let location = r.diagnostics[0].location.as_ref().unwrap();
    let line = domain.lines().nth(location.line as usize - 1).unwrap();
    assert_eq!(
        &line[location.column as usize - 1..],
        "q)))",
        "{location:?}: {line}\n{r:#?}"
    );
}
