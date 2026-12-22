import RattleEncodingFlags

/-!
  # The linked signature encoding decision under consensus flags

  A successful strict check tests bit seven before the second nil
  epilogue. The consensus word clears that bit, so both the enabled
  and disabled paths have exact endpoints. Format errors stop at
  the start of the corresponding error construction.

  Checked claims:
  * The extra bit test reaches the nil-error epilogue in two cycles.
  * Every enabled or disabled path selects precisely the interpreter's
    outcome on the full nonempty signature.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

variable {sig : List UInt8} {flags : BtcLean.Script.Flags} {n : Nat}

/-- The low-S bit is clear in every consensus word, so the successful
strict check reaches the second nil-error epilogue after two cycles. -/
theorem signature_policy_skip
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (bits : r 2 = Spend.btcdFlagArgument flags) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 452, r, f, m, fs⟩
      (IntegerEnd 2 1323 r m fs) := by
  rattle_block mapped
  rw [ite_eq_left (by simpa [bits] using (consensus_bits flags).2)]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- With consensus flags in the receiver and a measured nonempty
signature, every encoding decision matches the Script interpreter
and preserves the original caller frame and user memory. -/
theorem signature_consensus
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (loaded : readLE m (r 0) 4 = Spend.btcdFlagArgument flags)
    (bytes : Eval.Strict.Bytes p m (r 3) sig) (len : sig.length = n + 1)
    (size : r 1 = word n) (small : n < 2 ^ 63) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, f, m, fs⟩
      (fun _ t => EncodingFrame (withFlags m r) m fs t ∧ EncodingBranches flags sig t.pc) := by
  have span : UserSpan p.readable (r 3) n := by
    have sub := bytes.access.field 0 n (by omega)
    simpa using sub
  obtain ⟨entry, k, u, path, run, frame, pass, skip, sites⟩ :=
    signature_decision (f := f) (fs := fs) mapped ex receiver aligned size small (fun _ _ _ => span)
  rw [encoding_pass_iff bytes len size, receiver_flags loaded, (consensus_bits flags).1] at pass
  rw [receiver_flags loaded, (consensus_bits flags).1, Bool.not_eq_true] at skip
  by_cases accepted : u.pc = btcdAMD64CheckSignatureEncodingBase + 452
  · have bits : u.regs 2 = Spend.btcdFlagArgument flags :=
      (frame.2.2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (receiver_flags loaded)
    have final := signature_policy_skip (f := u.flags) (fs := fs) mapped ex bits
    have eq : (⟨btcdAMD64CheckSignatureEncodingBase + 452, u.regs, u.flags, m, fs⟩ : State) = u := by
      rw [← accepted, ← frame.1, ← frame.2.1]
    rw [eq] at final
    obtain ⟨_, j, t, trace, done, _, pc, regs, mem, base⟩ := final
    change t.pc = btcdAMD64CheckSignatureEncodingBase + 1323 at pc
    have kept : EncodingFrame u.regs m fs t := ⟨mem, base, by rw [regs]; intros; rfl⟩
    refine ⟨entry, k + j, t, path.trans trace, run.append done, frame.trans kept, ?_⟩
    have valid := pass.mp accepted
    refine encoding_branches len ?_ (iff_of_true pc valid) (.inr (.inl pc))
    rw [pc, valid.1]
    decide
  obtain (off | error) := sites.resolve_left accepted
  · refine ⟨entry, k, u, path, run, frame, encoding_branches len skip ?_ (.inl off)⟩
    rw [off, skip.mp off]
    simp
  · refine ⟨entry, k, u, path, run, frame, encoding_branches len skip ?_ (.inr (.inr error))⟩
    refine iff_of_false ?_ (pass.not.mp accepted)
    intro hit
    rw [hit, encoding_error_sites.2] at error
    contradiction

#assert_axioms signature_policy_skip
#assert_axioms signature_consensus

end BtcLean.Impl.ISA.X86.Rattle
