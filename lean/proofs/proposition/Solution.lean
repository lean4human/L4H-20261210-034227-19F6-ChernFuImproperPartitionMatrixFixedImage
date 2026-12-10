-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.PartitionMatrix.ChernFuImage

open D5.S3.Combinatorics.PartitionMatrix.ChernFuImage

private def chernFuToUpstream {n k : ℕ} (P : ChernFuFixedImage.NativePM n k) : NativePM n k :=
  ⟨P.cell, P.upper, P.partition, P.row_nonempty, P.column_nonempty, P.label_order⟩

private def chernFuFromUpstream {n k : ℕ} (P : NativePM n k) : ChernFuFixedImage.NativePM n k :=
  ⟨P.cell, P.upper, P.partition, P.row_nonempty, P.column_nonempty, P.label_order⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn e hlen he
  have characterization := D5.S3.Combinatorics.PartitionMatrix.ChernFuImage.result n hn e hlen he
  constructor
  · rintro ⟨k, P, hImproper, hImage⟩
    exact characterization.mp ⟨k, chernFuToUpstream P, hImproper, hImage⟩
  · intro hCriterion
    obtain ⟨k, P, hImproper, hImage⟩ := characterization.mpr hCriterion
    exact ⟨k, chernFuFromUpstream P, hImproper, hImage⟩
