import BtcLean.Impl.ISA.RV64.Decode.BlockTooMany
import BtcLean.Impl.ISA.RV64.Decode.CanPreallocate
import BtcLean.Impl.ISA.RV64.Decode.TxOpen
import BtcLean.Impl.ISA.RV64.Decode.ReadVarInt
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Parse.TxTakes

/-!
  # The block reader of btcd on RV64: the number of transactions

  Checked claims:

  * `leads_blockCount`: the function reads the number of transactions. It returns an error if the
    number is not complete, or if the input is too short for so many transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p : Word}
  {cost k : Nat} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- What the function does behind the number of transactions. -/
def BehindCount (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (cost : Nat) (p : Word)
    (k : Nat) (m : Memory) (bs : List UInt8) (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ n rest heap u, CompactSize.decode bs = some (n, rest) → n.toNat * 10 ≤ rest.length →
    BlockState G S r m₀ cost p (k - 3 * G.fee) heap rest → Same (r 10, 128) m heap →
    readLE heap (r 2 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n.toNat →
    u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread →
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 462#64, u, heap⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out)

set_option maxRecDepth 65536 in
/-- The function reads the number of transactions and compares it with its limits. -/
theorem leads_blockCount (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (state : BlockState G S r m₀ cost p k m bs) (paid : 11 * G.fee ≤ k)
    (small : bs.length ≤ 4000000)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (refused : (∀ n rest (txs : List Tx) t, CompactSize.decode bs = some (n, rest) →
      decodeElems n.toNat rest ≠ some (txs, t)) → ∀ q heap, q 10 ≠ 0#64 → out q heap)
    (next : BehindCount G S r m₀ cost p k m bs out) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 218#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  obtain ⟨now, vars, buf, apart, buffer⟩ := state
  have near := blockCount.loaded (vars.code .blockDecode)
  have near₂ := blockSize.loaded (vars.code .blockDecode)
  have near₃ := blockSizeEnd.loaded (vars.code .blockDecode)
  have near₄ := blockCountEnd.loaded (vars.code .blockDecode)
  have ⟨code, jumps, _, cap, slot, _, _, _, _, _, msg, table, self, enc⟩ := vars
  have own₁ := args.spill
  have own₂ := args.msg
  have own₃ := args.self
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockFrame blockRanges blockDepth txDepth at now
  unfold blockFrame blockRanges at apart
  go_rest 296
  go_run
  go_call leads_readVarInt (bs := bs) lib.rt lib.gl lib.tables jumps code with q heap got
  replace vars := vars.same code jumps (by region) (by region) (by region) (by region)
    (by region) (by region)
  have header : Same (r 10, 128) m heap := by region
  unfold VarIntOut at got
  go_run
  match eq : CompactSize.decode bs with
  | none =>
    rw [eq] at got
    rw [ite_eq_right got]
    go_run 624
    refine leads_tailCount.refuse lib ready (e := q 11) (k := k - 3 * G.fee)
      (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (now.stores (by region)) buf apart ?_ got (by omega) ?_ ?_
        (refused fun n rest txs t found => by rw [eq] at found; cases found)
    all_goals rv_fact
  | some (n, rest) =>
    rw [eq] at got
    obtain ⟨good, buffer', count⟩ := got
    rw [ite_eq_left good]
    go_run
    have left := count_takes eq
    have short (bad : rest.length < n.toNat * 10) : ∀ n rest (txs : List Tx) t,
        CompactSize.decode bs = some (n, rest) → decodeElems n.toNat rest ≠ some (txs, t) := by
      intro n' rest' txs t found
      rw [eq] at found
      cases found
      rw [elems_short (fun _ _ _ found => Parse.tx_takes found) bad]
      exact nofun
    have same : n.toBitVec.toNat = n.toNat := rfl
    by_cases few : n.toBitVec.toNat ≤ 400001
    swap
    · rw [ite_eq_right few]
      exact leads_blockTooMany lib args ready (k := k - 3 * G.fee)
        ⟨now, vars, buf, apart, buffer'⟩ (by omega) (by rv_fact) (by rv_fact)
          (refused (short (by omega)))
    rw [ite_eq_left few]
    go_run
    refine leads_know (P := fun heap => BlockFrame G S r p heap) (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      fun vars => ?_
    iterate 8 rv_fact
    refine leads_know (P := fun heap => BufferAt G S heap (r 12) rest) (buffer'.same (by region))
      fun buffer => ?_
    go_call leads_canPreallocate (bs := rest) (least := 10) lib.gl lib.tables code with q₁ heap₁ got
    replace vars := vars.same code jumps (by region) (by region) (by region) (by region)
      (by region) (by region)
    replace buffer := buffer.same (heap := heap₁) (by region)
    have header' : Same (r 10, 128) heap heap₁ := by region
    go_run
    by_cases enough : n.toBitVec.toNat * 10 ≤ rest.length
    · rw [ite_eq_left enough] at got
      rw [ite_eq_left got.2]
      exact next n rest heap₁ _ eq enough ⟨now, vars, buf, apart, buffer⟩
        (fun x hit => (header' x hit).trans (header x hit)) (by
          rv_fact
          rw [← same, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rv_fact) (by rv_fact)
    rw [ite_eq_right enough] at got
    rw [ite_eq_right got.2]
    go_run 592
    refine leads_tailSize.refuse lib ready (e := q₁ 11) (k := k - 3 * G.fee)
      (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (now.stores (by region)) buf apart ?_ got.2 (by omega)
        ?_ ?_ (refused (short (by omega)))
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
