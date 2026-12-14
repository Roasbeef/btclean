import BtcLean.Impl.ISA.RV64.VerifyInputs

/-!
  # VerifyScript passes the interpreter's access checks

  The two calls place execution data at different offsets. Both use
  the same child frame, the same canary and the same error argument.

  Checked claims:
  * Both canary reads are outside the interpreter's writes.
  * The interpreter may write the code separator and error fields.
  * Those fields and its frame leave the caller's headers and saves intact.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

variable {p : Permissions} {m heap : Memory} {r regs : Nat → Word}
  {base sp guard canary err a : Word} {n : Nat}

/-- The arguments identify one of the two execution data objects and
the caller's error slot. -/
def Fields (sp err : Word) (regs : Nat → Word) : Prop :=
  (regs 15 = sp + 216 ∨ regs 15 = sp + 344) ∧ regs 16 = err

/-- Both execution data writes are strictly inside the verifier's frame. -/
theorem Fields.outside (fields : Fields sp err regs) (safe : Outside sp err a n) :
    Eval.Outside regs a n := by
  obtain ⟨obj, status⟩ := fields
  unfold Eval.Outside
  rw [status]
  refine ⟨?_, ?_, safe.2.2⟩ <;> rcases obj with h | h <;> rw [h, BitVec.add_assoc]
  · exact safe.1.storeField 252 4 (by decide)
  · exact safe.1.storeField 380 4 (by decide)
  · exact safe.1.storeField 249 1 (by decide)
  · exact safe.1.storeField 377 1 (by decide)

/-- Both reads of the caller's live canary are still safe for the interpreter. -/
theorem Environment.guardAccess (env : Environment p m base sp err guard canary)
    (fields : Fields sp err regs) :
    Eval.Canary p m base (child sp) guard canary regs :=
  ⟨env.ptr.1, env.ptr.2.1, env.ptr.2.2.2.1, fields.outside env.ptr.2.2,
    env.value.1, env.value.2.1, env.value.2.2.2.1, fields.outside env.value.2.2⟩

/-- The verifier owns the writable execution data fields. A supplied
error slot is separate from both execution data objects and both frames. -/
theorem Environment.outputs (env : Environment p m base sp err guard canary)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (fields : Fields sp err regs) :
    Eval.Outputs p (child sp) regs ∧ Eval.Separate regs := by
  obtain ⟨obj, status⟩ := fields
  unfold Eval.Outputs Eval.Separate
  rw [status]
  have output (off : Word) (n : Nat) (hi : off.toNat + n ≤ 720)
      (width : n = 1 ∨ n = 4 ∨ n = 8) (ok : off.toNat % n = 0) :
      Eval.Output p (child sp) (sp + off) n := by
    refine ⟨Spend.rvSlot write aligned hi width ok, ?_⟩
    simpa using ((child_apart sp).field off.toNat n hi).flip
  have separate (nz : err ≠ 0) (off : Word) (n : Nat) (hi : off.toNat + n ≤ 720) :
      DisjointRead err 4 (sp + off) n := by
    simpa using (env.status nz).2.1.field off.toNat n hi
  refine ⟨⟨?_, ?_, fun nz => ⟨(env.status nz).1, (env.status nz).2.2⟩⟩, ?_⟩
  · rcases obj with h | h <;> rw [h, BitVec.add_assoc] <;>
      exact output _ _ (by decide) (by decide) (by decide)
  · rcases obj with h | h <;> rw [h, BitVec.add_assoc] <;>
      exact output _ _ (by decide) (by decide) (by decide)
  · intro nz
    rcases obj with h | h <;> rw [h, BitVec.add_assoc, BitVec.add_assoc] <;>
      exact ⟨separate nz _ _ (by decide), separate nz _ _ (by decide)⟩

/-- The interpreter's execution data and error updates leave the
verifier's flag word, vectors and save area intact. -/
theorem Environment.resultWord (env : Environment p m base sp err guard canary)
    (fields : Fields sp err regs)
    (k : Word) (fits : k.toNat + 8 ≤ 720) (gap : k.toNat + 8 ≤ 104 ∨ 600 ≤ k.toNat) :
    readLE (Eval.result regs m) (sp + k) 8 = readLE m (sp + k) 8 := by
  have away (d : Word) (n : Nat) (lo : 104 ≤ d.toNat) (hi : d.toNat + n ≤ 600) :
      DisjointRead (sp + d) n (sp + k) 8 := by
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := i.isLt
    omega
  apply Eval.result_read
  obtain ⟨obj, status⟩ := fields
  unfold Eval.Outside
  rw [status]
  refine ⟨?_, ?_, fun nz => ?_⟩
  · rcases obj with h | h <;> rw [h, BitVec.add_assoc] <;>
      exact away _ _ (by decide) (by decide)
  · rcases obj with h | h <;> rw [h, BitVec.add_assoc] <;>
      exact away _ _ (by decide) (by decide)
  · simpa using (env.status nz).2.1.field k.toNat 8 fits

private theorem keptWord (env : Environment p m base sp err guard canary)
    (fields : Fields sp err regs) (frame : Scan.Framed (Eval.result regs m) heap (child sp) 1744)
    (k : Word) (fits : k.toNat + 8 ≤ 720) (gap : k.toNat + 8 ≤ 104 ∨ 600 ≤ k.toNat) :
    readLE heap (sp + k) 8 = readLE m (sp + k) 8 := by
  have safe := (child_apart sp).field k.toNat 8 fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe
  exact (frame _ _ safe).trans (env.resultWord fields k fits gap)

/-- Neither the execution data nor the interpreter stack changes the
outer verifier's vector headers, canary or saved registers. -/
theorem Environment.written (env : Environment p m base sp (r 15) guard canary)
    (fields : Fields sp (r 15) regs)
    (frame : Scan.Framed (Eval.result regs m) heap (child sp) 1744)
    (saved : Saved m sp canary r) :
    readLE heap (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Written r sp canary m heap := by
  refine ⟨keptWord env fields frame 8 (by decide) (by decide), ?_, ?_, saved.after ?_⟩
  · intro a n safe
    rw [frame _ _ safe.2.1, Eval.result_read _ (fields.outside safe)]
  · exact fun k _ hi => keptWord env fields frame k (by omega) (.inl hi)
  · exact fun k lo hi => keptWord env fields frame k hi (.inr lo)

/-- Neither the execution data nor the interpreter stack changes the
outer verifier's vector headers, canary or saved registers. -/
theorem Environment.intact (env : Environment p m base sp (r 15) guard canary)
    (fields : Fields sp (r 15) regs)
    (frame : Scan.Framed (Eval.result regs m) heap (child sp) 1744)
    (headers : Stacks sp m) (saved : Saved m sp canary r) :
    Intact r sp canary m heap := by
  obtain ⟨_, keep, words, stable⟩ := env.written fields frame saved
  exact ⟨keep, headers.after words, stable⟩

end BtcLean.Impl.ISA.RV64.Verify
