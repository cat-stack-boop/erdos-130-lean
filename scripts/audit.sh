#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='\bsorry\b|\badmit\b|\bsorryAx\b|\bnative_decide\b|\binterval_decide\b|^\s*(axiom|opaque|unsafe)\b'

if rg -n "$forbidden_pattern" --glob '*.lean' .; then
  echo "Forbidden declaration or proof shortcut found in release sources." >&2
  exit 1
fi

lake build Erdos130.MainTheorem Erdos130

audit_output="$(mktemp)"
trap 'rm -f "$audit_output"' EXIT

lake env lean --trust=0 Audit.lean | tee "$audit_output"

expected='depends on axioms: [propext, Classical.choice, Quot.sound]'
normalized_output="$(tr '\n' ' ' < "$audit_output" | tr -s '[:space:]' ' ')"
expected_count="$(printf '%s\n' "$normalized_output" | grep -Fo "$expected" | wc -l | tr -d ' ')"
all_count="$(printf '%s\n' "$normalized_output" | grep -Fo 'depends on axioms:' | wc -l | tr -d ' ')"

if [[ "$expected_count" -ne 4 || "$all_count" -ne 4 ]]; then
  echo "Unexpected axiom report. Expected four standard-axiom reports." >&2
  exit 1
fi

echo "Release audit passed."
