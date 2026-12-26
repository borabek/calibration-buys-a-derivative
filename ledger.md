# Ledger of numbers

`checks/ledger.py` tests this page. The first list is recomputed: each phrase is built from the stored results and must stand in the text word for word. For the second list the files are named and their existence is tested, but the numbers are not compared again.

## Recomputed: study S12

| Text | Phrase or row | Stored in `results/` | Made by |
|---|---|---|---|
| shifts.tex | `$109$ of $112$ pairs on the roads and for $71$ of $112$ pairs on the loans` | fields_*.json | `study/fields.py` |
| shifts.tex | `It can change for $3$ and $39$ pairs` | fields_*.json | `study/fields.py` |
| shifts.tex | `All $25$ predictions on the roads held, and $13$ of $27$ on the loans failed` | fields_verdict.txt | `study/fields_verdict.py` |
| shifts.tex | `All & $52$ & $39$` | fields_verdict.txt | `study/fields_verdict.py` |
| shifts.tex | `by $0.003$ to $0.011$ in AUROC` | fields_loans.json | `study/fields.py` |
| shifts.tex | `Of the $170$ pairs with a lead of at least $0.01$ today, $3$ can change, and none of the $100$ pairs` | fields_*.json | `study/shift_tables.py` |
| shifts.tex | `The largest lead that can be lost is $0.016$` | fields_*.json | `study/shift_tables.py` |
| shifts.tex | `by up to $0.011$ on the roads and $0.024$ on the loans` | fields_*.json | `study/fields.py` |
| shifts.tex | `in at most $18$ of $448$ ordered comparisons, and by $0.0033$ at most` | fields_*.json | `study/fields.py` |
| shifts.tex | `all $64$ AUROC values and $896$ wins` | fields_second.txt | `checks/fields_second.py` |
| shifts.tex | `On $1000$ random problems with $3$ to $7$ groups` | fields_near.txt | `checks/fields_near.py` |
| shifts.tex | `On $2000$ random forms` | fields_near.txt | `checks/fields_near.py` |
| shifts.tex | `In a separate test on $1000$ random files` | package.txt | `checks/package.py` |
| paper.tex | `In the later years $39$ of the $52$ held. All $25$ on the roads held. The $13$ failures are on the loans` | fields_verdict.txt | `study/fields_verdict.py` |
| paper.tex | `this is certified for $109$ of $112$ pairs of models, and on the loans for $71$ of $112$. The order can change for $3$ pairs on the roads an ...` | fields_*.json | `study/fields.py` |
| paper.tex | `$k^2U_k=0.250$, $0.222$, $0.206$, $0.191$, $0.182$` | levels.txt | `checks/levels.py` |
| paper.tex | `$37$ of the $42$ predictions held. \emph{Five failed}, and by the locked rule the claim that reversals between hospitals occur in new years  ...` | ny_hosp_verdict.txt | `study/ny_hosp_verdict.py` |
| main.tex | `37 of 42 held; the claim of reversals between hospitals in new years dropped by the locked rule` | ny_hosp_verdict.txt | `study/ny_hosp_verdict.py` |
| main.tex | `hospitals, for the state & $94$ & $4$ & $0$ & $2$ of $56$ & $24$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| main.tex | `hospitals, in each hospital & $94$ & $17$ & $2$ & $12$ of $56$ & $24$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| main.tex | `service areas, for the state & $8$ & $0$ & $0$ & $0$ of $56$ & $26$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| main.tex | `service areas, in each area & $8$ & $0$ & $1$ & $6$ of $56$ & $27$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| main.tex | `diagnostic categories, for the state & $18$ & $3$ & $3$ & $1$ of $56$ & $25$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| main.tex | `diagnostic categories, in each & $18$ & $6$ & $8$ & $14$ of $56$ & $25$` | ny_hosp.txt, ny_hosp_rehearsal.txt | `study/ny_hosp.py` |
| shifts.tex | `Roads, GB & global & 43 & 260{,}878 & 0.599--0.713 & 0.043\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, GB & local & 43 & 260{,}878 & 0.627--0.724 & 0.028\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, US & global & 45 & 176{,}521 & 0.736--0.912 & 0.030\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, US & local & 45 & 176{,}521 & 0.740--0.912 & 0.026\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, states & global & 23 & 162{,}790 & 0.520--0.556 & 0.167\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, states & local & 23 & 162{,}790 & 0.532--0.565 & 0.170\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, lenders & global & 11 & 82{,}422 & 0.548--0.583 & 0.162\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, lenders & local & 11 & 82{,}422 & 0.555--0.590 & 0.144\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, GB & global & 0 & 28 & 0 & 0.0113 & 0.0050 & boosting & 0.0000\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, GB & local & 1 & 27 & 0 & 0.0115 & 0.0042 & boosting & 0.0000\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, US & global & 1 & 27 & 0 & 0.0065 & 0.0001 & boosting & 0.0000\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Roads, US & local & 1 & 27 & 0 & 0.0061 & 0.0001 & boosting & 0.0000\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, states & global & 8 & 20 & 0 & 0.0150 & 0.0002 & forest & 0.0028\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, states & local & 8 & 20 & 0 & 0.0163 & 0.0023 & logistic-3 & 0.0087\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, lenders & global & 11 & 17 & 0 & 0.0174 & 0.0009 & logistic-3 & 0.0111\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `Loans, lenders & local & 12 & 14 & 2 & 0.0242 & 0.0025 & forest & 0.0076\\` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `(0.0012,0.0004) (0.0017,-0.0010) (0.0022,0.0012) (0.0046,0.0011) (0.0064,0.0047) (0.0081,0.0049) (0.0125,0.0098) (0.0136,0.0108) (0.0177,0.0 ...` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `(0.0011,-0.0001) (0.0011,-0.0001) (0.0073,0.0066) (0.0074,0.0067) (0.0108,0.0100) (0.0109,0.0100) (0.0114,0.0100) (0.0116,0.0101) (0.0120,0. ...` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `(0.0002,-0.0169) (0.0003,-0.0048) (0.0005,-0.0096) (0.0006,-0.0137) (0.0007,-0.0111) (0.0008,-0.0036) (0.0008,-0.0052) (0.0013,-0.0055) (0.0 ...` | shift_tables.txt | `study/shift_tables.py` |
| shifts.tex | `$43$ groups & $0.0118$ & $0.0070$` | fields_second.txt | `checks/fields_second.py` |
| shifts.tex | `$43$ groups & $0.0010$ & $0.0007$` | fields_second.txt | `checks/fields_second.py` |
| shifts.tex | `$43$ groups & $0.0008$ & $0.0134$` | fields_second.txt | `checks/fields_second.py` |
| shifts.tex | `$23$ groups & $0.0083$ & $0.0005$` | fields_second.txt | `checks/fields_second.py` |
| shifts.tex | `$23$ groups & $0.0006$ & $0.0047$` | fields_second.txt | `checks/fields_second.py` |

## Tables and figures of the other studies

| Text | Label | Stored in `results/` | Made by |
|---|---|---|---|
| paper.tex | fig:dcsd | states_50000_confirmation.json | `study/run_audit.py` |
| paper.tex | tab:states | states_50000_confirmation.json, states_200000_confirmation.json | `study/run_audit.py` |
| paper.tex | tab:rev | study_2019.json | `study/study_2019.py` |
| paper.tex | tab:pop | populations_2019.json | `study/study_populations.py` |
| paper.tex | tab:s3c | states_2022_2023.json | `study/study_states.py` |
| paper.tex | tab:other | stroke_hospitals.json, health_2024.json | `study/stroke_hospitals.py`, `study/health_2024.py` |
| paper.tex | tab:slopes | output of the script | `checks/one_derivative_lower.py` |
| paper.tex | tab:mixed | output of the script | `checks/mixed_groups.py`, `lean/BlendAudit/MixedGroups.lean` |
| paper.tex | tab:groupings | groupings_rehearsal_2022.json, groupings_2024.json | `study/groupings_2024.py` |
| paper.tex | numbers of groups from the spread (`eq:spreadnumber`): 3, 450, thousands | spread_number.txt | `checks/spread_number.py 2024` |
| paper.tex | tab:dim | output of the script | `checks/dimension_law.py` |
| paper.tex | tab:engine | output of the script | `checks/engine.py`, `checks/conic_benchmark.py` |
| paper.tex | tab:formal | lean_axioms.txt | `lean/Axioms.lean` |
| paper.tex | tab:checks | output of the script | `checks/` |
| main.tex | tab:ny | ny_hosp.json, ny_hosp_rehearsal.json | `study/ny_hosp.py` |
| main.tex | tab:fields | study_2019.json, groupings_2024.json, fields_verdict.txt, ny_hosp_verdict.txt | `study/study_2019.py`, `study/groupings_2024.py`, `study/fields_verdict.py`, `study/ny_hosp_verdict.py` |
| main.tex | tab:metrics | output of the script | `checks/` |
| certificates.tex | tab:certs | robust_2022_2023.json, design_2024.json, limits_2024.json | `study/robust_run.py`, `study/design_run.py`, `study/limits_run.py` |

Numbers in the running text of these studies come from the file of the table in the same section. Figures `law`, `stairs` and `rev` and the overview table are drawn from formulas.
