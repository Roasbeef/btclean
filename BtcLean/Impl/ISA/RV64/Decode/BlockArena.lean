import BtcLean.Impl.ISA.RV64.Decode.BlockCount
import BtcLean.Impl.ISA.RV64.Decode.BlockLoop

/-!
  # The buffers of the loop in btcd's block reader

  Checked claims:

  * `leads_blockArena`: the function gets an empty script buffer and makes an array for the
    addresses of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p : Word}
  {cost k n : Nat} {h : BlockHeader} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- The values of a script buffer without chunks. -/
def blankArena (d : Word) (cap : Nat) : Arena := ⟨d, cap, [], 0#64, 0, 0, 0⟩

set_option maxRecDepth 65536 in
/-- The function gets its buffers for `n` transactions. -/
theorem leads_blockArena (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (state : BlockState G S r m₀ cost p k m bs) (header : HeaderIn m (r 10) h)
    (count : readLE m (r 2 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n)
    (few : n ≤ 400001) (short : bs.length ≤ 4000000)
    (paid : blockBudget G 0 bs n + 2 * G.fee + 2 * (8 * n) ≤ k)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (next : ∀ q heap a d s k, q 2 = r 2 + 18446744073709551320#64 → q 27 = G.thread →
      q 7 = 0#64 → q 6 = BitVec.ofNat 64 n →
      BlockLoop G S r m₀ ⟨r 2, blockRanges r, cost, m₀⟩ (arenaRanges s ++ [(a, 72), (p, 8)]) p a d n
        h [] s [] n k heap bs →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 696#64, q, heap⟩
        (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out)) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 462#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  obtain ⟨now, vars, buf, apart, buffer⟩ := state
  have near := blockArena.loaded (vars.code .blockDecode)
  have near₂ := blockNext.loaded (vars.code .blockDecode)
  have ⟨code, jumps, _, _, _, _, _, _, _, _, msg, _, _, _⟩ := vars
  have rt := lib.rt
  have barrier := rt.flag
  have own₁ := args.spill
  have own₂ := args.msg
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockFrame blockRanges blockDepth txDepth at now
  unfold blockFrame blockRanges at apart
  go_rest 296
  go_run
  go_call lib.pools.getArena S _ _ with q₁ heap₁ ⟨type, d₀, cap, blank, new₁, new₂, apart₁⟩
  have ⟨self, array, few₀, ptr, len, room₀, size, space, off⟩ := blank
  have pointer : Within S.I (0x563dc0#64, 48) := lib.tables.transactionPointer.own
  have width : readLE S.start 0x563dc0#64 8 = 8#64 :=
    lib.tables.transactionPointer.read 0 8 8 (by decide)
  rw [show arenaType = 0x52e220#64 from rfl] at type
  go_run
  trace_state
  go_call rt.makeSlice S _ _ 8 0 n 8 with q₂ heap₂ ⟨new₃, slots, _⟩
  go_run
  go_meet 0x2a323a [5 ↦ r 10, 6 ↦ BitVec.ofNat 64 n, 10 ↦ q₂ 10] with q₃ heap₃
  go_run 696
  sorry

end BtcLean.Impl.ISA.RV64.Decode
