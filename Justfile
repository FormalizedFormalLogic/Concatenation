default:
    @just --list

cache:
    lake exe cache get
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/Foundation --package Foundation \
      || echo "Foundation's cache is incomplete; the build will compile the rest from source"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/Concatenation \
      || echo "Concatenation's cache is incomplete; the build will compile the rest from source"

build: cache
    lake build

axiom-audit:
    lake exe forgive Concatenation

open-problems:
    lake exe open_problems Concatenation --repository FormalizedFormalLogic/Concatenation \
      --output pages/open-problems/open-problems.json

import-graph:
    lake exe graph --to Concatenation import_graph.png import_graph.pdf import_graph.html

mk-all:
    lake exe mk_all --lib Concatenation --module

hooks:
    lefthook install
