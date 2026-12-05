#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

mathlib_tag=v4.37.0-rc2
mathlib_revision=0c200c9b54fe785fbaeea52be8f47c60245788bc

if [[ ! -e mathlib4 && ! -L mathlib4 ]]; then
  git clone --depth 1 --branch "$mathlib_tag" https://github.com/leanprover-community/mathlib4.git mathlib4
fi

if [[ ! -f mathlib4/Mathlib.lean ]] ||
   [[ "$(git -C mathlib4 rev-parse --verify HEAD 2>/dev/null)" != "$mathlib_revision" ]]; then
  printf 'Expected mathlib4 to be a Mathlib checkout at %s (%s).\n' "$mathlib_revision" "$mathlib_tag" >&2
  exit 1
fi
