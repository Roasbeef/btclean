import BtcLean.Impl.ISA.RV64.EngineWitnessSumResult

/-!
  # Three RV64 handler slots across the hash calls

  The nested service responses permit independent private scratch.
  Recover the handler's incoming link, the dispatcher's incoming
  link and the saved engine without preserving private scratch.

  Checked claims:
  * The three slots contain their original values at SHA-256 entry.
  * Stores entirely below the handler frame preserve all three.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

/-- The live words needed above the digest routines are the return
links into the dispatcher and executeOpcode and the saved engine. -/
def HashLinks (m : Memory) : Prop :=
  readLE m (hashBase old + 136) 8 = btcdRV64DispatchOpcodeBase + 2710 ∧
  readLE m (hashBase old + 248) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
  readLE m (hashBase old + 288) 8 = window 0

/-- An effect missing these three slots preserves their values. -/
theorem HashLinks.after (links : HashLinks m) (frame : Framed m heap base n)
    (handler : DisjointRead base n (hashBase old + 136) 8)
    (dispatch : DisjointRead base n (hashBase old + 248) 8)
    (receiver : DisjointRead base n (hashBase old + 288) 8) : HashLinks heap :=
  ⟨(frame _ _ handler).trans links.1, (frame _ _ dispatch).trans links.2.1,
    (frame _ _ receiver).trans links.2.2⟩

/-- An effect entirely below the handler frame preserves all three words. -/
theorem HashLinks.below (links : HashLinks m) (frame : Framed m heap base n)
    (bound : base.toNat + n ≤ (hashBase old + 136).toNat) : HashLinks heap := by
  apply links.after frame
  all_goals exact separate (bound.trans (by decide)) (by decide) (.inl (bound.trans (by decide)))

/-- Both return links and the engine saved on the actual pop path
survive the allocator and the first checked call into Hash160. -/
theorem HashAt.links (run : HashAt m i sig h signature key t) : HashLinks t.mem := by
  obtain ⟨s, a, entered, req, _, _, _, call⟩ := run.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, _, _, _, _, _, ret, _⟩ := entered
  obtain ⟨link, _, _, _, caller, vm⟩ := req.saved separateHash
  have before : HashLinks a.mem := ⟨link.trans ret, caller.trans atCall.links.1, vm⟩
  have zero : Framed a.mem (zeroDigest a.mem) (window 4) 20 := by
    intro x n away
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ih (fun j hj => away j (by omega)),
        zeroDigest_outside _ _ (away n (by omega))]
  have saved := before.after zero (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
  rw [call.mem, hashBuffer]
  apply saved.after (show Framed _ _ (hashBase old + 240) 8 from
    fun _ _ gap => gap.read_store _ _)
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The Hash160 prologue and the checked SHA call preserve these
slots including the word immediately below the cleared result area. -/
theorem ShaAt.links (run : ShaAt m i sig h signature key u) : HashLinks u.mem := by
  obtain ⟨a, entry, call⟩ := run.1
  have before := entry.links
  rw [call.memory, shaStores]
  have saved : HashLinks (shaSpills a.mem (hashBase old) (a.regs 1) (a.regs 10)) := by
    simp (disch := decide) only [HashLinks, shaSpills, DisjointRead.read_field]
    exact before
  apply saved.after (shaClearBytes_framed _ _ _ le_rfl)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
