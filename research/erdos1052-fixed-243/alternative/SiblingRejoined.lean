import SiblingStep
import SiblingChunks

open OMA.P_Erdos1052_z3_e5_fermat33_part2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  apply step_from_search
  intro m P C
  exact d0 C

#print axioms OMA.solution
