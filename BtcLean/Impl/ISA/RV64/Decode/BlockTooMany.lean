import BtcLean.Impl.ISA.RV64.Decode.BlockRefuse
import BtcLean.Impl.ISA.RV64.Decode.TxErrors

/-!
  # The block reader of btcd on RV64: too many transactions

  Checked claims:

  * `leads_blockTooMany`: the function makes an error with a text and returns it.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p : Word}
  {cost k : Nat} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- There are too many transactions. -/
theorem leads_blockTooMany (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (state : BlockState G S r m₀ cost p k m bs) (paid : 8 * G.fee ≤ k)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (refused : ∀ q heap, q 10 ≠ 0#64 → out q heap) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 252#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  obtain ⟨now, vars, buf, apart, buffer⟩ := state
  have rt := lib.rt
  have tables := lib.tables
  have near := blockErrorCount.loaded (vars.code .blockDecode)
  obtain ⟨code, jumps, back, cap, slot, back_fn, back_chan, back_buf, back_cap, back_vars, msg,
    table, self, enc⟩ := vars
  have own₁ := args.spill
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockFrame blockRanges blockDepth txDepth at now
  unfold blockFrame blockRanges at apart
  go_rest 296
  have type : Within S.I (0x51aaa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x51aaa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0x5e2f98#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5e2f98#64, 344) := tables.limits.shown
  have barrier := rt.flag
  go_hold limits
  go_run
  go_call rt.convT64 with v₁ heap₁ ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  go_run
  go_call rt.sprintf _ _ _ [(v₁ 10, 8), (0x5e2f98#64, 344)] 2 with q heap₂ ⟨short, text, _⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero] <;>
      exact .number _ 8 (by decide) (by region) (by region)
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap₃ ⟨new, obj, _⟩
  go_run
  go_meet 0x2a5556 [10 ↦ v 10] with w heap₄
  go_run 414
  refine leads_tailErrorCount.refuse lib ready (e := 6194944#64) (k := k - G.fee - G.fee - G.fee)
    ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ((now.stores (by region)).less
      (by unfold blockFrame blockRanges; region) (by unfold blockFrame blockRanges; region)
      (by region) le_rfl le_rfl) buf apart ?_ (by decide) (by omega) ?_ ?_ refused
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
