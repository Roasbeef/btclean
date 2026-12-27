import BtcLean.Impl.ISA.RV64.Decode.BlockRefuse
import BtcLean.Impl.ISA.RV64.Decode.ReadHeader

/-!
  # The block reader of btcd on RV64: the header

  Checked claims:

  * `leads_blockHeader`: the function reads the header of the block from the input. It returns an
    error if the input is too short.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go
open BtcLean.Serialize

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p : Word}
  {cost k : Nat} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- What the function does behind the header. -/
def BehindHeader (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (cost : Nat) (p : Word)
    (k : Nat) (bs : List UInt8) (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ h rest heap u, Codec.decode bs = some (h, rest) → BlockState G S r m₀ cost p k heap rest →
    HeaderIn heap (r 10) h → u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread →
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 218#64, u, heap⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out)

set_option maxRecDepth 65536 in
/-- The function reads the header. -/
theorem leads_blockHeader (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (state : BlockState G S r m₀ cost p k m bs) (paid : G.fee ≤ k)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread) (u5 : u 5 = p)
    (u6 : u 6 = 8#64)
    (refused : Codec.decode (α := BlockHeader) bs = none → ∀ q heap, q 10 ≠ 0#64 → out q heap)
    (next : BehindHeader G S r m₀ cost p k bs out) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 192#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  obtain ⟨now, vars, buf, apart, buffer⟩ := state
  have near := blockHeader.loaded (vars.code .blockDecode)
  have near₂ := blockCount.loaded (vars.code .blockDecode)
  have near₃ := blockHeaderEnd.loaded (vars.code .blockDecode)
  have ⟨code, jumps, _, _, _, _, _, _, _, _, msg, table, self, enc⟩ := vars
  have own₁ := args.spill
  have own₂ := args.msg
  have own₃ := args.self
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockFrame blockRanges blockDepth txDepth at now
  unfold blockFrame blockRanges at apart
  go_rest 296
  go_run
  go_call leads_readHeader (bs := bs) lib.rt lib.gl lib.tables jumps code with q heap got
  replace vars := vars.same code jumps (by region) (by region) (by region) (by region)
    (by region) (by region)
  unfold HeaderOut at got
  go_run
  match eq : (Codec.decode bs : Option (BlockHeader × List UInt8)) with
  | some (h, rest) =>
    rw [eq] at got
    obtain ⟨good, buffer', header⟩ := got
    rw [ite_eq_left good]
    exact next h rest heap _ eq ⟨now, vars, buf, apart, buffer'⟩ header (by rv_fact) (by rv_fact)
  | none =>
    rw [eq] at got
    rw [ite_eq_right got]
    go_run 656
    refine leads_tailHeader.refuse lib ready (e := q 10) (k := k)
      (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (now.stores (by region)) buf apart ?_ got paid ?_ ?_
        (refused eq)
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
