# MPLHH

Implementation and data for *Two-Dimensional Multi-Pallet Loading of Automotive Parts with Optional Demand and Part-Type Constraints*.

The Multi-Pallet Loading Hybrid Heuristic (MPLHH) minimizes pallet count first and then maximizes optional demand value. Assignment search uses large neighborhood search (LNS), the goal-driven approach (GDA), or a biased random-key genetic algorithm (BRKGA). The corresponding variants are MPLHH-LNS, MPLHH-GDA, and MPLHH-BRKGA.

## Contents

- `include/`, `src/`: the three MPLHH variants, shared packing routines, and the complete Gurobi model.
- `config/mplhh.ini`: algorithm parameters.
- `Instances/`: 300 benchmark instances in three Excel workbooks.
- `Experiment_Results/Experiment_Results.xlsx`: the paper's experimental results.

## Requirements and build

- C++17 compiler and CMake 3.22 or later.
- Gurobi C++ SDK and a valid license.

Set `GUROBI_HOME` to the SDK directory, then build from the repository root:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release --parallel
```

Build targets are `MPLHH-LNS`, `MPLHH-GDA`, `MPLHH-BRKGA`, and `pallet_gurobi`.

## Input and execution

Solvers read plain text. The header is `TOTAL n W L K`: part type count, pallet width, pallet length, and part type limit. Each subsequent row contains the part type ID, footprint length and width, mandatory stack count `A`, candidate optional stack count `B`, and cumulative values `V0` through `VB`. Dimensions are in millimeters and cumulative values are integers.

Use `Benchmark_Instances.xlsx` for the header and join the other two workbooks by `instance_id` and `part_type_id`. Order cumulative values by `optional_stack_count`. A small example, saved as `instance.txt`, is:

```text
TOTAL 2 1000 1200 5
P1 400 300 2 2 0 100 200
P2 600 400 1 1 0 150
```

On Windows, run:

```powershell
.\build\Release\MPLHH-LNS.exe instance.txt result.json 79253 config/mplhh.ini
.\build\Release\pallet_gurobi.exe instance.txt exact.json 60
```

Replace `MPLHH-LNS` with either alternative to select another assignment search method. Heuristic runs save the loading layout and a separate metrics JSON file. Append `--trace` to the heuristic command to record convergence events.

The default budget is 60 s, with 10% reserved for final solution strengthening. Set `enable_packing_feedback_repair=false` for the paper's convergence and sensitivity experiments. Setting `strengthening_time_fraction=0` disables final solution strengthening.

For G3600, replace `60` with `3600` in the Gurobi command. Gseq uses sequential limits of 2400 and 1200 s:

```powershell
.\build\Release\pallet_gurobi.exe instance.txt first.json 2400 0 minimal pallet_count -1 incumbent.sol
$first = Get-Content first.json -Raw | ConvertFrom-Json
if ($first.feasible) {
    .\build\Release\pallet_gurobi.exe instance.txt second.json 1200 0 minimal optional_demand_value $first.mixed_pallet_count incumbent.sol
}
```

Keep the lexicographically best feasible result from the two stages. The zero argument selects the automatic candidate pallet bound.
