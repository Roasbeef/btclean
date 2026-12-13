import BtcLean.Impl.ISA.RV64.VerifyStacks

/-!
  # VerifyScript memory across interpreter calls

  The caller owns 720 bytes. Each interpreter needs 1744 bytes below it.
  The optional error pointer is the only output outside those frames.
  The verifier keeps the vector headers and the saved area across calls.

  Checked claims:
  * Disjoint reads compose across phases of verification.
  * Preserving the save area or vector headers preserves the values
    used by the epilogue and stack test respectively.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

variable {r : Nat → Word} {m heap later : Memory}
  {sp err a canary : Word} {n lo hi : Nat}

/-- The callee's stack pointer after reserving its interpreter frame. -/
def child (sp : Word) : Word := sp + (-1744)

/-- A range outside both frames and the supplied error output. -/
def Outside (sp err a : Word) (n : Nat) : Prop :=
  DisjointRead sp 720 a n ∧ DisjointRead (child sp) 1744 a n ∧
    (err ≠ 0 → DisjointRead err 4 a n)

/-- Every disjoint caller read has its original value. -/
def Preserved (sp err : Word) (m heap : Memory) : Prop :=
  ∀ a n, Outside sp err a n → readLE heap a n = readLE m a n

/-- The callee can be followed by another call with the same footprint. -/
theorem Preserved.trans (first : Preserved sp err m heap)
    (second : Preserved sp err heap later) : Preserved sp err m later :=
  fun a n away => (second a n away).trans (first a n away)

/-- Text outside both frames and the optional output stays mapped. -/
theorem Preserved.mapped {code : Array (BitVec 8)} (h : Preserved sp err m heap)
    (away : Outside sp err a code.size) (image : Text.Mapped a code m) :
    Text.Mapped a code heap := by
  intro i hi
  have eq := h (a + BitVec.ofNat 64 i) 1
    ⟨away.1.field i 1 (by omega), away.2.1.field i 1 (by omega),
     fun nz => (away.2.2 nz).field i 1 (by omega)⟩
  rw [readByte, readByte] at eq
  apply Eq.trans _ (image i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Every eight-byte read in the half-open stack interval is unchanged. -/
def Keeps (sp : Word) (lo hi : Nat) (m heap : Memory) : Prop :=
  ∀ off : Word, lo ≤ off.toNat → off.toNat + 8 ≤ hi →
    readLE heap (sp + off) 8 = readLE m (sp + off) 8

/-- The interval can be kept across two partial executions. -/
theorem Keeps.trans (first : Keeps sp lo hi m heap)
    (second : Keeps sp lo hi heap later) : Keeps sp lo hi m later :=
  fun off low high => (second off low high).trans (first off low high)

/-- A stack prefix write cannot change a subsequent word in this frame. -/
theorem keeps_upper (frame : Framed m heap sp lo) : Keeps sp lo 720 m heap := by
  intro off low high
  apply frame
  intro i h
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A disjoint output field or child frame cannot change a word in this frame. -/
theorem keeps_outside (frame : Framed m heap a n) (safe : DisjointRead a n sp 720) :
    Keeps sp lo 720 m heap := by
  intro off _ high
  apply frame
  simpa using safe.field off.toNat 8 high

/-- Writing the optional error code preserves the entire separate caller frame. -/
theorem keeps_report (m : Memory) (code : Word)
    (safe : err ≠ 0 → DisjointRead err 4 sp 720) :
    Keeps sp lo 720 m (report m err code) := by
  by_cases h : err = 0
  · simp only [report, ite_eq_left h]
    exact fun _ _ _ => rfl
  simp only [report, ite_eq_right h]
  exact keeps_outside (fun _ _ sep => sep.read_store _ _) (safe h)

/-- The saved canary and all thirteen saved registers survive the body. -/
theorem Saved.after (saved : Saved m sp canary r) (kept : Keeps sp 600 720 m heap) :
    Saved heap sp canary r := by
  unfold Keeps at kept
  simpa (disch := decide) only [Saved, kept] using saved

/-- Both work vectors are still empty if the six pointer slots are preserved. -/
theorem Stacks.after (headers : Stacks sp m) (kept : Keeps sp 56 104 m heap) :
    Stacks sp heap := by
  unfold Keeps at kept
  simpa (disch := decide) only [Stacks, kept] using headers

end BtcLean.Impl.ISA.RV64.Verify
