#!/bin/sh
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"${PYTHON:-python3}" -B model.py > model.log
"${PYTHON:-python3}" -B stress.py > stress.log
lean Bounds.lean > verify.log
if grep -Eq 'sorryAx|error:|warning:' verify.log; then exit 1; fi
cat verify.log
tail -2 stress.log
