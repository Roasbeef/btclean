import BtcLean.Impl.ISA.RV64.EvalOversizeReturn
import BtcLean.Impl.ISA.RV64.VerifyCountFinish

/-!
  # Verifier state across an oversized locking push

  Checked claims:
  * The initial verifier prefix preserves the allocator and delete entries.
  * The failed interpreter preserves both unallocated stack headers,
    the saved verifier words and all live reads outside the three
    frames and optional error output.
  * The verifier code remains mapped through the two heap calls.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {m heap : Memory} {r : Nat → Word} {s t back : State}
  {eval sp guard canary data err buf a : Word} {n : Nat}

/-- All executable bytes are outside the verifier and interpreter
stack writes and the optional error slot. -/
theorem outsideText (frames : Frames p sp) (env : Environment p m eval sp err guard canary)
    (ex : Span p.executable a n) : Outside sp err a n :=
  ⟨Eval.writableApart frames.2.1 ex, Eval.writableApart frames.2.2.2.2 ex,
    fun nz => Eval.writableApart (env.status nz).1.2 ex⟩

/-- The reader sees the original heap entry points at the second interpreter call. -/
theorem readerInputs (frames : Frames p sp) (env : Environment p m eval sp err guard canary)
    (inputs : Eval.Payload.Inputs p live m eval (child sp) guard data n)
    (keep : Preserved sp err m heap) :
    Eval.Payload.Inputs p live heap eval (child sp) guard data n :=
  { inputs with
    alloc := ⟨inputs.alloc.1,
      keep.mapped (outsideText frames env inputs.alloc.2.2.2) inputs.alloc.2.1, inputs.alloc.2.2⟩
    release := ⟨inputs.release.1,
      keep.mapped (outsideText frames env inputs.release.2.2.2) inputs.release.2.1,
      inputs.release.2.2⟩ }

/-- The live verifier image survives the reader call, the external
release including its spills, and the interpreter epilogue. -/
theorem discardMapped {code : Array (BitVec 8)}
    (calls : Eval.Payload.Discarded p live response eval (child sp) buf n s back)
    (path : CheckedTrace p back t) (write : Span p.writable (child sp + -112) 112)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, first, _, ask, _, abi⟩ := calls
  unfold Eval.Payload.Allocated at first
  have loaded := first.mapped image ex span
  have retain := Eval.Payload.remainingSpan span (Eval.writableApart write ex.2)
  exact path.mapped (abi.2.2.mapped retain (ask.1.mapped loaded ex.2)) ex.2

/-- The verifier's original registers and live external reads remain
available even after the release has reused the entire reader frame. -/
theorem discardFrame {base : Word}
    (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem)
    (span : Span live sp 720) (failed : Eval.Payload.Rejected live (child sp) s.regs s.mem t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a k, Span live a k → Outside sp (r 15) a k → DisjointRead (child sp + -112) 112 a k →
      readLE t.mem a k = readLE m a k := by
  obtain ⟨_, _, _, _, _, _, _, dst, status, _⟩ := call
  obtain ⟨_, _, _, _, effects⟩ := failed
  obtain ⟨prior, headers, saved⟩ := intact
  have fields : Fields sp (r 15) s.regs := ⟨.inr dst, status⟩
  have same (k : Word) (fits : k.toNat + 8 ≤ 720) (gap : k.toNat + 8 ≤ 104 ∨ 600 ≤ k.toNat) :
      readLE t.mem (sp + k) 8 = readLE s.mem (sp + k) 8 := by
    have safe : s.regs 16 ≠ 0 → DisjointRead (s.regs 16) 4 (sp + k) 8 := by
      rw [status]
      intro nz
      simpa using (env.status nz).2.1.field k.toNat 8 fits
    have original := (env.after prior).resultWord fields k fits gap
    change readLE (report (Eval.pending s.regs s.mem) (s.regs 16) 0) (sp + k) 8 = _ at original
    rw [Eval.statusRead safe] at original
    refine (effects _ _ ?_ ?_ ?_ safe).trans original
    · simpa using span.field k.toNat 8 fits
    · simpa using (readerApart sp).field k.toNat 8 fits
    · simpa using (child_apart sp).field k.toNat 8 fits
  refine ⟨headers.after ?_, saved.after ?_, ?_⟩
  · exact fun k _ hi => same k (by omega) (.inl hi)
  · exact fun k lo hi => same k hi (.inr lo)
  · intro a k protectedSpan safe lower
    have clear := fields.outside safe
    rw [effects a k protectedSpan lower safe.2.1 clear.2.2, Eval.pending_read _ clear,
      prior _ _ safe]

end BtcLean.Impl.ISA.RV64.Verify
