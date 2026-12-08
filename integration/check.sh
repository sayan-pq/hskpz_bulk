#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
revision=9e6b8dd11ea50337a49209352a9624c0ba61f7a5
source_repo="${1:-https://github.com/YCL95/six-vertex-airy-lean.git}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT

cd "$root"
if [[ ! -f mathlib4/lakefile.lean ]]; then
  echo "Run bash scripts/setup-mathlib.sh to prepare the pinned Mathlib checkout." >&2
  exit 1
fi

bundled="$root/integration/vendor/six-vertex-airy-lean"
if [[ $# -eq 0 && -d "$bundled" ]]; then
  printf 'Using bundled six-vertex source at revision %s with the compatibility patch applied.\n' "$revision"
  cp -a -- "$bundled" "$work/six-vertex"
else
  git clone --quiet --no-checkout "$source_repo" "$work/six-vertex"
  git -C "$work/six-vertex" checkout --quiet --detach "$revision"
  git -C "$work/six-vertex" apply "$root/integration/six-vertex-ahchar.patch"
fi
ln -s "$(realpath mathlib4)" "$work/six-vertex/mathlib4"
sed 's/"name": "halfSpaceKPZ"/"name": "aggarwal_huang"/' \
  lake-manifest.json > "$work/six-vertex/lake-manifest.json"
(
  cd "$work/six-vertex"
  lake --log-level=error build SixVertexJams.BrownianEdgeIdentification SixVertexJams.BrownianGibbs SixVertexJams.AiryFredholmGap
)

lake build HalfSpaceKPZ.Probability.AHUnitBridge HalfSpaceKPZ.Polymer.AHGibbsExterior \
  HalfSpaceKPZ.Polymer.AHWeightedPointExpansion HalfSpaceKPZ.Polymer.KPZTheorem13 \
  HalfSpaceKPZ.Polymer.AiryRankedShiftRecognition

export LEAN_PATH="$work:$work/six-vertex/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for module in AHReferenceLaws AHGibbs AHWeightedCorrelations AHAiryCountLaw AHAggarwalHuangTransfer; do
  lake env lean -o "$work/$module.olean" "integration/$module.lean"
done
lake env lean integration/AHAxioms.lean
# Keep all proof artifacts. The final audit does not execute HalfSpaceKPZ compiler IR.
# Omitting those IR mappings lets the combined import fit the Linux mmap limit.
python3 - "$root/.lake/build/lib/lean" "$work/theorem13.setup.json" <<'PYTHON'
import json
import sys
from pathlib import Path

library = Path(sys.argv[1])
artifacts = {}
for olean in (library / "HalfSpaceKPZ").rglob("*.olean"):
    module = ".".join(olean.relative_to(library).with_suffix("").parts)
    parts = [str(olean)]
    server = olean.with_suffix(".olean.server")
    private = olean.with_suffix(".olean.private")
    if server.is_file():
        parts.append(str(server))
    if private.is_file():
        if not server.is_file():
            raise SystemExit(f"Missing artifact {server}")
        parts.append(str(private))
    artifacts[module] = [parts, []]
setup = {
    "name": "AHTheorem13",
    "isModule": False,
    "importArts": artifacts,
    "dynlibs": [],
    "plugins": [],
    "options": {},
}
Path(sys.argv[2]).write_text(json.dumps(setup))
PYTHON
lake env lean -j1 --setup="$work/theorem13.setup.json" integration/AHTheorem13.lean
