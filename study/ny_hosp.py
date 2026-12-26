"""Study S13 (study/prereg_ny_hosp.md): death in hospital, New York State, all hospitals. The protocol of study S12 (fields.py, unchanged) applied to a fourth field.
ny_hosp.py pack YEAR      turns the downloaded table of a year into a compact file and removes the table
ny_hosp.py rehearse       models fitted on 2019 and compared on 2021 and 2022
ny_hosp.py run            models fitted on 2019, 2021 and 2022 and compared on 2023 and 2024, once; refuses without study/prereg_ny_hosp.lock
ny_hosp.py verdict        the locked predictions against the stored results
Data: New York State Department of Health, SPARCS de-identified inpatient discharges, one record per discharge (health.data.ny.gov).
People: adults (18 and older), not pregnancy or newborn (major diagnostic categories 14 and 15), hospital known, not transferred to another short-term hospital (the outcome is then unknown), risk of mortality known.
Outcome: the patient died in hospital. Groups: hospitals; the eight health service areas; the major diagnostic categories.
Features: age group, severity of illness, risk of mortality, sex, type of admission, emergency department, major diagnostic category, the 150 most frequent diagnosis related groups of 2019 (the rest in one class), medical or surgical, payer.
The comparison uses a fixed half of the discharges of the target years (a random draw with the year as seed); this half is the population of the statements. The whole table does not fit in memory with the encoding of fields.py."""
import json, os, sys, time
import numpy as np, pandas as pd
sys.path[:0] = ['study', 'checks']
import fields
COLS = dict(permanent_facility_id='hospital', hospital_service_area='area', age_group='age_group', gender='gender', type_of_admission='admission', emergency_department_indicator='ed', apr_mdc_code='mdc', apr_drg_code='drg', ccsr_diagnosis_code='diagnosis',
            apr_severity_of_illness_code='severity', apr_risk_of_mortality='risk', apr_medical_surgical='surgical', payment_typology_1='payer', patient_disposition='disposition')
AGE = {'18 to 29': 0, '30 to 49': 1, '50 to 69': 2, '70 or Older': 3}; RISK = {'Minor': 1, 'Moderate': 2, 'Major': 3, 'Extreme': 4}
FIELD = dict(groups=('hospital', 'area', 'mdc'), nums=['age', 'severity', 'risk'], cats=['gender', 'admission', 'ed', 'mdc', 'drg', 'surgical', 'payer'], few=['age', 'risk', 'admission'], early=[[2019], [2021, 2022]], late=[2023, 2024])
HERE = 'data/fields/ny_hosp'

def pack(year):
    d = pd.read_csv(f'{HERE}/sparcs_{year}.csv', dtype=str, usecols=list(COLS)).rename(columns=COLS); n0 = len(d)
    d = d[d.age_group.isin(list(AGE)) & ~d.mdc.isin(['14', '15']) & d.hospital.notna() & d.risk.isin(list(RISK)) & (d.disposition != 'Short-term Hospital')]
    out = pd.DataFrame(dict(hospital=d.hospital.str.lstrip('0'), area=d.area.fillna('unknown'), mdc=d.mdc, age=d.age_group.map(AGE).astype('int8'), severity=pd.to_numeric(d.severity).astype('int8'), risk=d.risk.map(RISK).astype('int8'),
                            gender=d.gender, admission=d.admission, ed=d.ed, drg=d.drg, diagnosis=d.diagnosis, surgical=d.surgical, payer=d.payer, y=(d.disposition == 'Expired').astype('int8'))).astype({c: 'category' for c in ['hospital', 'area', 'mdc', 'gender', 'admission', 'ed', 'drg', 'diagnosis', 'surgical', 'payer']})
    out.reset_index(drop=True).to_pickle(f'{HERE}/ny_{year}.pkl.gz'); os.remove(f'{HERE}/sparcs_{year}.csv'); print(f'{year}: {n0} discharges, {len(out)} kept, {int(out.y.sum())} deaths, {out.hospital.nunique()} hospitals')
def load(years, half=False):
    top = set(pd.read_pickle(f'{HERE}/ny_2019.pkl.gz').drg.value_counts().index[:150]); out = []
    for y in years:
        d = pd.read_pickle(f'{HERE}/ny_{y}.pkl.gz')
        if half: d = d[np.random.default_rng(y).random(len(d)) < .5]
        out.append(d.drop(columns='diagnosis'))
    d = pd.concat(out, ignore_index=True).astype({c: str for c in ['hospital', 'area', 'mdc', 'drg']}); d['drg'] = d.drg.where(d.drg.isin(top), 'other'); return d
fields.FIELDS['ny'] = FIELD; fields.LOAD['ny'] = load

if __name__ == '__main__':
    t0 = time.time(); mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'pack': pack(sys.argv[2]); sys.exit()
    if mode == 'verdict': import ny_hosp_verdict; sys.exit(ny_hosp_verdict.main())
    if mode not in ('rehearse', 'run'): sys.exit(__doc__)
    name = 'results/ny_hosp.json' if mode == 'run' else 'results/ny_hosp_rehearsal.json'
    if mode == 'run': assert os.path.exists('study/prereg_ny_hosp.lock'), 'the plan is not locked yet'; assert not os.path.exists(name), 'the locked run happens once'
    if mode == 'rehearse': o = fields.compare('ny', load(FIELD['early'][0]), load(FIELD['early'][1], half=True))
    else: o = fields.compare('ny', load(FIELD['early'][0] + FIELD['early'][1]), load(FIELD['late'], half=True))
    json.dump(o, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f} s')
