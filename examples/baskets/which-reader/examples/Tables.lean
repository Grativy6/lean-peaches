import WhichReader
open RunNames WhichReader
theorem measured_edition : project Edition (entries 6) = [0, 0, 1, 1, 2, 2] := by rfl
theorem measured_profile : project Profile (entries 6) = [0, 1, 0, 1, 0, 1] := by rfl
theorem measured_image : project Image (entries 6) = [0, 1, 2, 3, 2, 3] := by rfl
theorem measured_warning : project Warning (entries 6) = [0, 0, 1, 1, 1, 1] := by rfl
theorem measured_edit : project anyone (entries 6) = [0, 0, 0, 0, 0, 0] := by rfl
theorem measured_info : project anyone (entries 6) = [0, 0, 0, 0, 0, 0] := by rfl
theorem by_edition_image_0 : Possible 6 Edition Image 0 = [0] := by rfl
theorem by_edition_image_1 : Possible 6 Edition Image 1 = [0] := by rfl
theorem by_edition_image_2 : Possible 6 Edition Image 2 = [1, 2] := by rfl
theorem by_edition_image_3 : Possible 6 Edition Image 3 = [1, 2] := by rfl
theorem by_edition_image_4 : Possible 6 Edition Image 4 = [] := by rfl
theorem by_edition_warning_0 : Possible 6 Edition Warning 0 = [0] := by rfl
theorem by_edition_warning_1 : Possible 6 Edition Warning 1 = [1, 2] := by rfl
theorem by_edition_warning_2 : Possible 6 Edition Warning 2 = [] := by rfl
theorem by_edition_edition_0 : Possible 6 Edition Edition 0 = [0] := by rfl
theorem by_edition_edition_1 : Possible 6 Edition Edition 1 = [1] := by rfl
theorem by_edition_edition_2 : Possible 6 Edition Edition 2 = [2] := by rfl
theorem by_edition_edition_3 : Possible 6 Edition Edition 3 = [] := by rfl
theorem by_edition_profile_0 : Possible 6 Edition Profile 0 = [0, 1, 2] := by rfl
theorem by_edition_profile_1 : Possible 6 Edition Profile 1 = [0, 1, 2] := by rfl
theorem by_edition_profile_2 : Possible 6 Edition Profile 2 = [] := by rfl
theorem by_edition_edit_0 : Possible 6 Edition anyone 0 = [0, 1, 2] := by rfl
theorem by_edition_edit_1 : Possible 6 Edition anyone 1 = [] := by rfl
theorem by_image_image_0 : Possible 6 Image Image 0 = [0] := by rfl
theorem by_image_image_1 : Possible 6 Image Image 1 = [1] := by rfl
theorem by_image_image_2 : Possible 6 Image Image 2 = [2] := by rfl
theorem by_image_image_3 : Possible 6 Image Image 3 = [3] := by rfl
theorem by_image_image_4 : Possible 6 Image Image 4 = [] := by rfl
theorem by_image_warning_0 : Possible 6 Image Warning 0 = [0, 1] := by rfl
theorem by_image_warning_1 : Possible 6 Image Warning 1 = [2, 3] := by rfl
theorem by_image_warning_2 : Possible 6 Image Warning 2 = [] := by rfl
theorem by_image_edition_0 : Possible 6 Image Edition 0 = [0, 1] := by rfl
theorem by_image_edition_1 : Possible 6 Image Edition 1 = [2, 3] := by rfl
theorem by_image_edition_2 : Possible 6 Image Edition 2 = [2, 3] := by rfl
theorem by_image_edition_3 : Possible 6 Image Edition 3 = [] := by rfl
theorem by_image_profile_0 : Possible 6 Image Profile 0 = [0, 2] := by rfl
theorem by_image_profile_1 : Possible 6 Image Profile 1 = [1, 3] := by rfl
theorem by_image_profile_2 : Possible 6 Image Profile 2 = [] := by rfl
theorem by_image_edit_0 : Possible 6 Image anyone 0 = [0, 1, 2, 3] := by rfl
theorem by_image_edit_1 : Possible 6 Image anyone 1 = [] := by rfl
theorem by_profile_image_0 : Possible 6 Profile Image 0 = [0] := by rfl
theorem by_profile_image_1 : Possible 6 Profile Image 1 = [1] := by rfl
theorem by_profile_image_2 : Possible 6 Profile Image 2 = [0] := by rfl
theorem by_profile_image_3 : Possible 6 Profile Image 3 = [1] := by rfl
theorem by_profile_image_4 : Possible 6 Profile Image 4 = [] := by rfl
theorem by_profile_warning_0 : Possible 6 Profile Warning 0 = [0, 1] := by rfl
theorem by_profile_warning_1 : Possible 6 Profile Warning 1 = [0, 1] := by rfl
theorem by_profile_warning_2 : Possible 6 Profile Warning 2 = [] := by rfl
theorem by_profile_edition_0 : Possible 6 Profile Edition 0 = [0, 1] := by rfl
theorem by_profile_edition_1 : Possible 6 Profile Edition 1 = [0, 1] := by rfl
theorem by_profile_edition_2 : Possible 6 Profile Edition 2 = [0, 1] := by rfl
theorem by_profile_edition_3 : Possible 6 Profile Edition 3 = [] := by rfl
theorem by_profile_profile_0 : Possible 6 Profile Profile 0 = [0] := by rfl
theorem by_profile_profile_1 : Possible 6 Profile Profile 1 = [1] := by rfl
theorem by_profile_profile_2 : Possible 6 Profile Profile 2 = [] := by rfl
theorem by_profile_edit_0 : Possible 6 Profile anyone 0 = [0, 1] := by rfl
theorem by_profile_edit_1 : Possible 6 Profile anyone 1 = [] := by rfl
theorem by_triv_image_0 : Possible 6 triv Image 0 = [0] := by rfl
theorem by_triv_image_1 : Possible 6 triv Image 1 = [1] := by rfl
theorem by_triv_image_2 : Possible 6 triv Image 2 = [2, 4] := by rfl
theorem by_triv_image_3 : Possible 6 triv Image 3 = [3, 5] := by rfl
theorem by_triv_image_4 : Possible 6 triv Image 4 = [] := by rfl
theorem by_triv_warning_0 : Possible 6 triv Warning 0 = [0, 1] := by rfl
theorem by_triv_warning_1 : Possible 6 triv Warning 1 = [2, 3, 4, 5] := by rfl
theorem by_triv_warning_2 : Possible 6 triv Warning 2 = [] := by rfl
theorem by_triv_edition_0 : Possible 6 triv Edition 0 = [0, 1] := by rfl
theorem by_triv_edition_1 : Possible 6 triv Edition 1 = [2, 3] := by rfl
theorem by_triv_edition_2 : Possible 6 triv Edition 2 = [4, 5] := by rfl
theorem by_triv_edition_3 : Possible 6 triv Edition 3 = [] := by rfl
theorem by_triv_profile_0 : Possible 6 triv Profile 0 = [0, 2, 4] := by rfl
theorem by_triv_profile_1 : Possible 6 triv Profile 1 = [1, 3, 5] := by rfl
theorem by_triv_profile_2 : Possible 6 triv Profile 2 = [] := by rfl
theorem by_triv_edit_0 : Possible 6 triv anyone 0 = [0, 1, 2, 3, 4, 5] := by rfl
theorem by_triv_edit_1 : Possible 6 triv anyone 1 = [] := by rfl
