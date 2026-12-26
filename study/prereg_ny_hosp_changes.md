# Study S13: changes after the lock

Written on 25 December 2026, after `prereg_ny_hosp.lock` (time stamp 25 December 2026, 00:32:39 GMT) and after the tables of 2023 and 2024 were downloaded, before any model was fitted on them. Only the reading of the files was repaired, as the plan allows. The locked files did not change.

1. In the table of 2024 the column `hospital_service_area` is called `health_service_area`. It was downloaded under the old name. So the sentence of the plan that the column names are the same for all years was wrong for 2024.
2. Labels that are written differently, rewritten to those of the early years by `ny_hosp_read.py` before `ny_hosp.py pack`: age groups `0-17`, `18-29`, `30-49`, `50-69` in 2024; the emergency department indicator `Y`/`N` in 2023 and 2024 (`true`/`false` before); the area `Capital/Adirondacks` in 2024.
3. In 2024 the risk of mortality has the new value `Undetermined`. Such records are left out by the rule of the plan, risk of mortality known. Nothing was changed for this.

Row counts agree with the counts that the portal reports: 2,125,754 discharges in 2023 and 2,196,737 in 2024. After the rules of the plan: 1,579,591 kept with 53,046 deaths in 207 hospitals (2023), and 1,640,150 with 53,597 deaths in 205 hospitals (2024).

| File | SHA-256 |
|---|---|
| study/ny_hosp_read.py | 7478e62176a8a7057b0e72cf364d64050ca15ccf4a1b497ba3b14a26b650a57e |
| data/fields/ny_hosp/ny_2023.pkl.gz | 41a240b2c8c800b8b20d83d84dc1f67e54b61a04ef30e095be919483c2f6cf8a |
| data/fields/ny_hosp/ny_2024.pkl.gz | 78c694b9e9cb19db6247b9014a0f717690fb6ce8c53f46750ed7b4d819c36db2 |
