import BtcLean.Impl.ISA.RV64.EngineWitnessFlagHashBack

/-!
  # The last code separator after RV64 HASH160

  The switch into the locking program resets the code separator.
  It lies outside the SHA spills, all three scratch areas and the
  digest's stack slot. The verifier can later select the whole script.

  Checked claims:
  * The checked HASH160 return retains the zero separator.
  * Tokenization, the ordinal update and dispatch preserve each fixed read.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE storeLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z : State}

/-- The measured digest path preserves the zero code separator,
including across all three service calls and publication of the digest. -/
theorem ReturnedHash.reset (run : ReturnedHash m sig hash signature key s u first second third z) :
    readLE z.mem (window 0 + 168) 8 = 0 := by
  obtain ⟨_, _, _, y, start, call⟩ := run.start.path
  have writes : Scan.Framed y.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have kept : readLE u.mem (window 0 + 168) 8 = 0 :=
    (writes _ _ (separate (by decide) (by decide) (by decide))).trans start.fixed.2
  have fixed : FixedRead (window 0) (window 1) (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  exact (run.held _ _ (fixedSpan fixed) (separate (by decide) (by decide) (by decide))
    fixed.away.2.2.1).trans kept

/-- Reading a token preserves every fixed field, including the
separator word set by the locking-script switch. -/
theorem tokenRead {before after : Memory}
    (step : ReadEffects before after (base old) (window 0)) :
    ∀ addr n, FixedRead (window 0) (window 1) addr n →
      readLE after addr n = readLE before addr n := by
  intro addr n fixed
  refine step.keep (fixed.apart ?_ ?_) (fixed.apart ?_ ?_) fixed.away.2.1
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Advancing the ordinal, reading a token and charging the next
opcode leave the fixed fields and separator unchanged. -/
theorem chargeRead {bytes rest : List UInt8} {pos ordinal count : Nat} {token : Script.Token}
    {a b w : State}
    (path : ReadPath permissions (base old) (window 0) 0x6000 0x9000 bytes pos 25
      ordinal count token rest a u)
    (stored : a.mem = storeLE 8 w.mem (window 0 + 160) (word ordinal))
    (mem : b.mem = hashMemory u.mem (dispatchBase old) (window 0) count) :
    ∀ addr n, FixedRead (window 0) (window 1) addr n →
      readLE b.mem addr n = readLE w.mem addr n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, details⟩ := path
  have effects := details.2.2.2.2.2.2.2.2.2.2
  rw [mem]
  intro addr n fixed
  refine (hashMemory_read (fixedDispatch fixed) fixed.away.2.2.2 _ _).trans
    ((tokenRead effects _ _ fixed).trans ?_)
  rw [stored, fixed.away.1.read_store]

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
