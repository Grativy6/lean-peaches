import examples.spectral.Contact
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let claims := [``Peaches.Contact.diameter, ``Peaches.Contact.overlap,
    ``Peaches.Contact.interpolate, ``Peaches.Contact.zeros, ``Peaches.Contact.product_contact,
    ``Peaches.Contact.last_image, ``Peaches.Contact.aligned, ``Peaches.Contact.tilted,
    ``Peaches.Contact.two_profiles, ``Peaches.Contact.one_unit, ``Peaches.Contact.seventeen]
  for c in claims do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{claims.length} named results checked."
