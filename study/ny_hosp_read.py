"""Study S13, repair of reading only (study/prereg_ny_hosp_changes.md): the tables of 2023 and 2024 write some labels differently from the early years.
ny_hosp_read.py YEAR   rewrites data/fields/ny_hosp/sparcs_YEAR.csv with the labels of the early years; nothing else changes
  age group   '0-17', '18-29', '30-49', '50-69' (2024)          ->  '0 to 17', '18 to 29', '30 to 49', '50 to 69'
  emergency   'Y', 'N' (2023, 2024)                             ->  'true', 'false'
  area        'Capital/Adirondacks' (2024)                      ->  'Capital/Adirond'
The column health_service_area of 2024 was downloaded under the old name hospital_service_area."""
import sys
import pandas as pd
y = sys.argv[1]; p = f'data/fields/ny_hosp/sparcs_{y}.csv'; d = pd.read_csv(p, dtype=str, keep_default_na=False)
d['age_group'] = d.age_group.replace({'0-17': '0 to 17', '18-29': '18 to 29', '30-49': '30 to 49', '50-69': '50 to 69'})
d['emergency_department_indicator'] = d.emergency_department_indicator.replace({'Y': 'true', 'N': 'false'})
d['hospital_service_area'] = d.hospital_service_area.replace({'Capital/Adirondacks': 'Capital/Adirond'})
d.to_csv(p, index=False); print(y, len(d), 'rows rewritten;', 'age groups', sorted(d.age_group.unique()), 'emergency', sorted(d.emergency_department_indicator.unique()))
