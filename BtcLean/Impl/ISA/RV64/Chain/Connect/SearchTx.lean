import BtcLean.Impl.ISA.RV64.Chain.Connect.SearchOutput
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
# The search for old outputs of one transaction

Checked claims:

* `searchObject`: the objects of the transactions.
* `searchNext`: after the output `j`, the function goes on with the next output or ends.
* `empty_rows`: a vector that ends where it begins has no records.
* `searchFrom`: the same from an output on, by induction.
* `searchTx`: the function asks the set for every output of the transaction, or it stops at an
  output that the set has.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c a d last : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {tx : Tx} {spent i j : Nat}
  {m heap : Memory}

/-- What the search keeps at the transaction `i` of the list at `d`. -/
def Searching (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (y : Hash256) (d : Word) (i spent : Nat) (out : State) : Prop :=
  (SearchRegs r (d + BitVec.ofNat 64 (16 * b.txs.val.length)) out.regs ∧
    out.regs 25 = d + BitVec.ofNat 64 (16 * i)) ∧ EarlyHeld r c y out.regs out.mem ∧
      ∃ x F', EarlyOpen site lib cell x spent F' [] out.mem

/-- A smaller number of requests is also a claim about a larger one. -/
theorem Searching.less {site : ConnectSite B K r pow s b e rest n c t F m} {k : Nat} {out : State}
    (h : Searching site lib cell y d i spent out) (le : spent ≤ k) :
    Searching site lib cell y d i k out := by
  obtain ⟨regs, held, x, F', now⟩ := h
  exact ⟨regs, held, x, F', now.less le⟩

/-- The object of the transaction `i`. -/
theorem searchObject (site : ConnectSite B K r pow s b e rest n c t F m)
    (start : readLE m (r 11 + 80#64) 8 = d) (same : Frozen p m heap) (lt : i < b.txs.val.length) :
    Given p 8 (d + BitVec.ofNat 64 (16 * i), 16) ∧ ∃ a,
      readLE heap (d + BitVec.ofNat 64 (16 * i)) 8 = a ∧ TxAt p a b.txs.val[i] heap := by
  obtain ⟨d', first, last, room, rows⟩ := (VectorAt.frozen site.ready.txs same).rows
  obtain rfl : d' = d := by
    rw [← first, site.ready.txs.header.first same 8 (by decide), start]
  obtain ⟨record, a, ptr, object⟩ := rows.at lt
  exact ⟨record, a, ptr, object⟩

set_option maxRecDepth 65536 in
/-- After the output `j` the function goes on with the next one, if there is one. -/
theorem searchNext (site : ConnectSite B K r pow s b e rest n c t F m)
    (start : readLE m (r 11 + 80#64) 8 = d) (lt : i < b.txs.val.length)
    (lt' : j < b.txs.val[i].body.outputs.val.length)
    (now : Searching site lib cell y d i spent ⟨coreRV64ConnectBlockBase + 974#64, u, heap⟩)
    (u8 : u 8 = BitVec.ofNat 64 j) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 974#64, u, heap⟩ fun out => out.mem = heap ∧
      Searching site lib cell y d i spent out ∧
        (out.pc = coreRV64ConnectBlockBase + 1192#64 ∧
            j + 1 = b.txs.val[i].body.outputs.val.length ∨
          out.pc = coreRV64ConnectBlockBase + 996#64 ∧
            j + 1 < b.txs.val[i].body.outputs.val.length ∧
              out.regs 8 = BitVec.ofNat 64 (j + 1) ∧
                out.regs 11 = readLE heap (d + BitVec.ofNat 64 (16 * i)) 8) := by
  obtain ⟨⟨regs, u25⟩, held, x, F', now⟩ := now
  dsimp only at regs u25 held now
  obtain ⟨⟨shown, fixed⟩, a, ptr, object⟩ := searchObject site start now.state.over.same lt
  obtain ⟨⟨listShown, listFixed⟩, q, first, last, room, -⟩ := object.outputs
  have u19 := regs.u19
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := b.txs.val[i].body.outputs.val.length) (by decide) (by omega),
    show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega), toNat_small (by omega)]
  refine name_regs fun w regs' => ?_
  have w8 : w 8 = BitVec.ofNat 64 (j + 1) := by subst regs'; rfl
  have w11 : w 11 = a := by subst regs'; rfl
  have w25 : w 25 = d + BitVec.ofNat 64 (16 * i) := by subst regs'; exact u25
  replace held : EarlyHeld r c y w heap := by subst regs'; exact held.turn rfl rfl
  replace regs := regs.after (w := w) (by
    subst regs'
    clear u25 u19 u8
    rv_keeps)
  clear regs' code'
  by_cases more : j + 1 < b.txs.val[i].body.outputs.val.length
  · rw [ite_eq_right (by omega)]
    exact .done ⟨rfl, ⟨⟨regs, w25⟩, held, x, F', now⟩, .inr ⟨rfl, more, w8, w11.trans ptr.symm⟩⟩
  · rw [ite_eq_left (by omega)]
    exact .done ⟨rfl, ⟨⟨regs, w25⟩, held, x, F', now⟩, .inl ⟨rfl, by omega⟩⟩

/-- A vector that ends where it begins has no records. -/
theorem empty_rows {q : Word} {k : Nat} (small : 40 * k < 2 ^ 64) :
    q + BitVec.ofNat 64 (40 * k) = q ↔ k = 0 := by
  constructor
  · intro same
    have zero : BitVec.ofNat 64 (40 * k) = 0#64 := by
      generalize BitVec.ofNat 64 (40 * k) = x at same
      bv_decide
    have := congrArg BitVec.toNat zero
    rw [toNat_small small] at this
    change _ = 0 at this
    omega
  · rintro rfl
    exact BitVec.add_zero q

/-- The function has looked for the outputs of the transaction `i` from `j` on, or it has found one
of them. -/
def SearchedTx (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (y : Hash256) (d : Word) (i j spent : Nat) (out : State) : Prop :=
  Searching site lib cell y d i spent out ∧
    (out.pc = coreRV64ConnectBlockBase + 1192#64 ∧
        (∀ k, j ≤ k → ¬OldOutput s.utxos b.txs.val i k) ∨
      out.pc = coreRV64ConnectBlockBase + 1032#64 ∧ ∃ k, OldOutput s.utxos b.txs.val i k)

/-- The function asks the set for the outputs from `j` on. -/
theorem searchFrom {total : Nat} (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (start : readLE m (r 11 + 80#64) 8 = d) (lt : i < b.txs.val.length)
    (lt' : j < b.txs.val[i].body.outputs.val.length)
    (few : spent + (b.txs.val[i].body.outputs.val.length - j) * V.cost ≤ total)
    (now : Searching site lib cell y d i spent ⟨coreRV64ConnectBlockBase + 996#64, u, heap⟩)
    (u8 : u 8 = BitVec.ofNat 64 j)
    (u11 : u 11 = readLE heap (d + BitVec.ofNat 64 (16 * i)) 8) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 996#64, u, heap⟩ (SearchedTx site lib cell y d i j
      (spent + (b.txs.val[i].body.outputs.val.length - j) * V.cost)) := by
  induction left : b.txs.val[i].body.outputs.val.length - j generalizing j spent u heap with
  | zero => omega
  | succ k ih =>
    rw [left, Nat.succ_mul] at few
    rw [Nat.succ_mul]
    obtain ⟨⟨regs, u25⟩, held, x, F', now⟩ := now
    obtain ⟨-, a, ptr, object⟩ := searchObject site start now.state.over.same lt
    refine (searchOutput site tools all (by omega) regs held now object (u11.trans ptr) u8).bind ?_
    rintro ⟨pc, w, mid⟩ ⟨⟨⟨regs, w8, w25⟩, held, F'', now⟩, ⟨rfl, new⟩ | ⟨rfl, old⟩⟩
    · refine (searchNext site start lt lt' ⟨⟨regs, w25.trans u25⟩, held, none, F'', now⟩ w8).bind ?_
      rintro ⟨pc, v, out⟩ ⟨same, later, ⟨rfl, last⟩ | ⟨rfl, more, v8, v11⟩⟩
      · refine .done ⟨later.less (by omega), .inl ⟨rfl, fun z le => ?_⟩⟩
        rintro ⟨_, small, old⟩
        obtain rfl : z = j := by omega
        exact new old
      · dsimp only at same v8 v11
        subst same
        have next : b.txs.val[i].body.outputs.val.length - (j + 1) = k := by omega
        refine (ih more (by rw [next]; omega) later v8 v11 next).mono ?_
        rintro out ⟨now, ⟨at_, none⟩ | found⟩
        · refine ⟨now.less (by omega), .inl ⟨at_, fun z le => ?_⟩⟩
          rcases Nat.eq_or_lt_of_le le with rfl | le
          · exact fun ⟨_, _, old⟩ => new old
          · exact none z le
        · exact ⟨now.less (by omega), .inr found⟩
    · exact .done ⟨Searching.less ⟨⟨regs, w25.trans u25⟩, held, none, F'', now⟩ (by omega),
        .inr ⟨rfl, j, lt, lt', old⟩⟩

set_option maxRecDepth 65536 in
/-- The function asks the set for all outputs of the transaction `i`. -/
theorem searchTx {total : Nat} (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (start : readLE m (r 11 + 80#64) 8 = d) (lt : i < b.txs.val.length)
    (few : spent + b.txs.val[i].body.outputs.val.length * V.cost ≤ total)
    (now : Searching site lib cell y d i spent ⟨coreRV64ConnectBlockBase + 958#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 958#64, u, heap⟩ (SearchedTx site lib cell y d i 0
      (spent + b.txs.val[i].body.outputs.val.length * V.cost)) := by
  obtain ⟨⟨regs, u25⟩, held, x, F', now⟩ := now
  dsimp only at regs u25 held now
  obtain ⟨⟨shown, fixed⟩, a, ptr, object⟩ := searchObject site start now.state.over.same lt
  obtain ⟨⟨listShown, listFixed⟩, q, first, last, room, -⟩ := object.outputs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [ite_congr (propext (empty_rows (by omega))) (fun _ => rfl) fun _ => rfl]
  by_cases none : b.txs.val[i].body.outputs.val.length = 0
  · rw [ite_eq_left none]
    rv_run code' 330
    refine name_regs fun w regs' => ?_
    refine .done ⟨⟨⟨regs.after ?_, ?_⟩, ?_, x, F', now.less (by omega)⟩, .inl ⟨rfl, ?_⟩⟩
    · subst regs'
      clear u25
      rv_keeps
    · subst regs'
      exact u25
    · subst regs'
      exact held.turn rfl rfl
    · rintro k - ⟨_, small, -⟩
      omega
  · rw [ite_eq_right none]
    refine name_regs fun w regs' => ?_
    refine searchFrom (j := 0) site tools all start lt (by omega) few ⟨⟨regs.after ?_, ?_⟩, ?_, x,
      F', now⟩ ?_ ?_
    · subst regs'
      clear u25
      rv_keeps
    · subst regs'
      exact u25
    · subst regs'
      exact held.turn rfl rfl
    · subst regs'
      rfl
    · subst regs'
      exact ptr.symm

end BtcLean.Impl.ISA.RV64.Chain
