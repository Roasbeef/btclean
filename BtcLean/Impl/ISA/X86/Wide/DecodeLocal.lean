import BtcLean.Impl.ISA.X86.Wide.Decode

/-!
  # The bytes of an instruction determine it

  An x86-64 instruction ends where its fields end. No instruction is the
  beginning of another one, because each field reads the bytes in order and
  looks at nothing after them.

  Checked claims:
  * `decode_local`: the instruction depends only on the bytes that it
    consumes.
  * `decode_unique`: at most one instruction starts at an address.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- The operand that two fields select. -/
theorem address_local (fs rex n mode rm) : Local (address fs rex n mode rm) := by
  unfold address
  repeat' first
    | exact Local.pure _
    | exact Local.byte
    | exact Local.check _
    | exact Local.signed _
    | refine Local.bind ?_ fun _ => ?_
    | split

/-- The operand byte. -/
theorem modRM_local (fs rex n) : Local (modRM fs rex n) :=
  .bind .byte fun _ => .bind (address_local _ _ _ _ _) fun _ => .pure _

/-- The operand byte with a register. -/
theorem pair_local (fs rex n) : Local (pair fs rex n) :=
  .bind (modRM_local _ _ _) fun _ => .pure _

/-- An immediate operand. -/
theorem immediate_local (n) : Local (immediate n) := .bind (.signed _) fun _ => .pure _

/-- A shift instruction. -/
theorem turned_local (op n dst count) : Local (turned op n dst count) := by
  unfold turned
  repeat' first
    | exact Local.pure _
    | exact Local.check _
    | refine Local.bind ?_ fun _ => ?_
    | split

/-- Follow the syntax of a decoder. -/
local macro "locality" : tactic => `(tactic|
  repeat' first
    | exact Local.pure _
    | exact Local.failure
    | exact Local.byte
    | exact Local.check _
    | exact Local.little _
    | exact Local.signed _
    | exact modRM_local _ _ _
    | exact pair_local _ _ _
    | exact immediate_local _
    | exact turned_local _ _ _ _
    | refine Local.bind ?_ fun _ => ?_
    | split
    | dsimp only)

/-- The two-byte opcodes on general registers. -/
theorem escaped_local (fs rep rex n code) : Local (escaped fs rep rex n code) := by
  unfold escaped; locality

/-- The vector opcodes. -/
theorem vector_local (fs size rep rex code) : Local (vector fs size rep rex code) := by
  unfold vector; locality

/-- The one-byte opcodes below 80. -/
theorem lower_local (fs rex n code) : Local (lower fs rex n code) := by
  unfold lower; locality

/-- The one-byte opcodes from 80. -/
theorem upper_local (fs rep rex n code) : Local (upper fs rep rex n code) := by
  unfold upper; locality

/-- The one-byte opcodes. -/
theorem primary_local (fs rep rex n code) : Local (primary fs rep rex n code) := by
  unfold primary; split
  · exact lower_local _ _ _ _
  · exact upper_local _ _ _ _ _

/-- The instruction behind its prefixes. -/
theorem body_local (size lock fs rep first) : Local (body size lock fs rep first) := by
  unfold body
  extract_lets rex n go
  have all code : Local (go code) := by
    simp only [go]
    split
    · refine .bind .byte fun second => ?_
      split
      · exact .bind (.check _) fun _ => vector_local _ _ _ _ _
      · exact .bind (.check _) fun _ => .bind (escaped_local _ _ _ _ _) fun _ =>
          .bind (.check _) fun _ => .pure _
    · exact .bind (.check _) fun _ => .bind (primary_local _ _ _ _ _) fun _ =>
        .bind (.check _) fun _ => .pure _
  split
  · exact .bind (.pure _) all
  · exact .bind .byte all

/-- An instruction with its prefixes. -/
theorem prefixed_local (k size lock fs rep) : Local (prefixed size lock fs rep k) := by
  induction k generalizing size lock fs rep with
  | zero => exact .failure
  | succ k ih =>
    refine .bind .byte fun first => ?_
    split
    all_goals first | exact ih _ _ _ _ | exact body_local _ _ _ _ _

/-- The instruction depends only on the bytes that it consumes. -/
theorem decode_local : Local decode := prefixed_local _ _ _ _ _

/-- At most one instruction starts at an address: if one sequence of bytes
continues another and each is one instruction, they are the same. -/
theorem decode_unique {bytes other more : List (BitVec 8)} {a b : Instruction}
    (one : decode bytes = some (a, [])) (two : decode other = some (b, []))
    (front : bytes = other ++ more) : a = b ∧ bytes = other :=
  decode_local.unique one two front

end BtcLean.Impl.ISA.X86.Wide
