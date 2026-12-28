import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockContextState

/-!
  # The start of btcd's checkBlockContext on RV64

  Checked claims:
  * `leads_contextEntry`: the function sets up its frame and goes to the check of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs ds : List (Word × Nat)} {cost : Nat} {b : BtcLean.Block} {D : DeploymentView}

/-- The run that a call with these registers and this memory starts. -/
def contextCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs ds : List (Word × Nat)) (cost : Nat) : SanityCall where
  A := ⟨r 2, [(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs ++ ds, cost, m⟩
  r := r
  sp := r 2 + 18446744073709551408#64
  bs := bs
  txs := txs
  hs := hs

/-- The registers at the call of the check of the header. -/
def HeaderCall (S : Given) (r q : Nat → Word) : Prop :=
  q 10 = S.data (r 11) ∧ q 11 = nodeTable ∧ q 12 = r 12 ∧ q 13 = r 13 ∧ q 14 = chainTable ∧
    q 15 = r 10 ∧ q 16 = 0#64

/-- Bit 0 of a word is in its low half. -/
private theorem low_bit (w : Word) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))) &&& 1#64 = w &&& 1#64 := by
  ext i lt
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.ushiftRight_zero, BitVec.getElem_one, BitVec.getLsbD_eq_getElem lt]
  by_cases zero : i = 0 <;> simp [zero]

set_option maxRecDepth 65536 in
/-- The function calls the check of the header at `0x2fb43e`. -/
theorem leads_contextEntry {post : Btcd.RiscV.State → Prop} (code : BlockContextCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs)
      (hs ++ ds) (max D.deep (G.deep + 808) + 208) cost)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (box : BlockBoxAt G S (r 11) b)
    (caches : List.Forall₂ (Caches G m hs) bs b.txs.val) (holds : D.holds m ds)
    (same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds)
    (able : ∀ s ∈ ds, Able G S s) (far : ∀ s ∈ ds, Away s hs)
    (next : BlockContextRoom G (contextCall r m bs b.txs.val hs ds cost) → ∀ q heap,
      BlockContextState G S D ds (contextCall r m bs b.txs.val hs ds cost) [] cost q heap →
      readLE heap (r 10 + 240#64) 8 = readLE m (r 10 + 240#64) 8 →
      readLE heap (r 10 + 248#64) 8 = readLE m (r 10 + 248#64) 8 →
      readLE heap ((contextCall r m bs b.txs.val hs ds cost).sp + 240#64) 4 &&& 1#64 =
        r 13 &&& 1#64 →
      HeaderCall S r q →
      Leads G.p G.lib ⟨0x2fb43e#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockContextBase, r, m⟩ post := by
  obtain ⟨jumps, work, header, context, points, time, code, witness, merkle, sizes⟩ := code
  have entered := ready.enter_stock (d := max D.deep (G.deep + 808)) (n := 208) caches holds
    same able far (by omega) (by decide) rfl
  have apart' : Apart (r 2 + 8#64, 32) (r 10 + 240#64, 16) := ready.separate.1 _ (.head _)
  clear same
  go_start 208
  simp only [subLiteral] at entered
  have fa : Away (r 2 + 18446744073709551408#64, 208)
      [(r 2 + 8#64, 32), (r 10 + 240#64, 16)] := fun s mem =>
    away s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  clear now away
  obtain ⟨now, stock⟩ := entered
  replace skirts := now.skirts
  have shown := box.shown
  have own := box.own
  have shown' := box.msg.shown
  go_run 86
  refine next ⟨?_, ?_, ?_, ?_, ?_, rfl, link, ‹r 27 = G.thread›⟩ _ _ ⟨?_, ?_, ⟨jumps, work, header,
    context, points, time, code, witness, merkle, sizes⟩, rfl, by tx_fact, ?_, ?_, ?_, ?_, ?_⟩
    ?_ ?_ ?_ ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩
  all_goals
    try dsimp only [contextCall]
    try simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
  · exact frame
  · exact args
  · exact fa _ (.tail _ (.head _))
  · exact apart'
  · go_state
  · exact stock.stores now (by region) (by region)
  all_goals first | tx_fact | (simp only [readMemory]; exact low_bit _)

end BtcLean.Impl.ISA.RV64.Chain
