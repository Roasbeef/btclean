import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyRepeat
import BtcLean.Impl.ISA.RV64.Chain.Connect.SearchTx

/-!
# The search for old outputs of the block

Checked claims:

* `searchHeight`: after the search the function reads the height of the block.
* `searchBlock`: the function finds an old output exactly if the block breaks the rule.
* `connectOld`: together with the decision before it, this is BIP30.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState CreatesNoUnspent bip30Rule)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c d : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent i total : Nat}
  {m heap : Memory}

/-- What the function keeps when it goes on to the script flags. -/
def HeightHeld (r : Nat → Word) (c : Word) (y : Hash256) (rest : Branch) (u : Nat → Word)
    (heap : Memory) : Prop := EarlyHeld r c y u heap ∧ u 14 = BitVec.ofNat 64 rest.length

/-- What `EarlyOpen` says without the best block. -/
theorem EarlyOpen.forget {site : ConnectSite B K r pow s b e rest n c t F m}
    {G : List (Word × Nat)} (now : EarlyOpen site lib cell x spent F' G heap) :
    EarlyOpen site lib cell none spent F' G heap := { now with best := by simp }

set_option maxRecDepth 65536 in
/-- After the search the function reads the height of the block. -/
theorem searchHeight {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (held : EarlyHeld r c y u heap) (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1198#64, u, heap⟩
      (EarlyAt site lib cell none 1202#64 spent [] (HeightHeld r c y rest)) := by
  obtain ⟨entry, -⟩ := site.branch.frozen now.state.over.same
  have small := entry.small
  have height := entry.height
  obtain ⟨links, -⟩ := entry.links
  rw [← site.tip] at links height
  obtain ⟨-, -, -, u26, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code' 340
  rw [narrow_ofNat, signed_small small]
  refine name_regs fun w regs' => ?_
  refine .done ⟨rfl, regs.after ?_, ⟨?_, ?_⟩, F', now.forget⟩
  · subst regs'
    clear u26
    rv_keeps
  · subst regs'
    exact held.turn rfl rfl
  · subst regs'
    rfl

/-- The end of the list. -/
private theorem last_row {z k : Nat} (one : 16 * z < 2 ^ 64) (two : 16 * k < 2 ^ 64) :
    d + BitVec.ofNat 64 (16 * z) = d + BitVec.ofNat 64 (16 * k) ↔ z = k := by
  constructor
  · intro same
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 same)
    rw [toNat_small one, toNat_small two] at this
    omega
  · rintro rfl
    rfl

/-- The result of the search. -/
def SearchedBlock (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library)
    (cell : Word) (y : Hash256) (i spent : Nat) (out : State) : Prop :=
  EarlyAt site lib cell none 1202#64 spent [] (HeightHeld r c y rest) out ∧
      (∀ z k, i ≤ z → ¬OldOutput s.utxos b.txs.val z k) ∨
    EarlyAt site lib cell none 1032#64 spent [] (EarlyHeld r c y) out ∧
      ∃ z k, OldOutput s.utxos b.txs.val z k

set_option maxRecDepth 65536 in
/-- The function goes over the transactions from `i` on. -/
theorem searchRest (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (start : readLE m (r 11 + 80#64) 8 = d) (room : d.toNat + 16 * b.txs.val.length < 2 ^ 63)
    (lt : i < b.txs.val.length)
    (few : spent + outputTotal (b.txs.val.drop i) * V.cost ≤ total)
    (now : Searching site lib cell y d i spent ⟨coreRV64ConnectBlockBase + 958#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 958#64, u, heap⟩
      (SearchedBlock site lib cell y i (spent + outputTotal (b.txs.val.drop i) * V.cost)) := by
  induction left : b.txs.val.length - i generalizing i spent u heap with
  | zero => omega
  | succ k ih =>
    rw [outputTotal_drop lt, Nat.add_mul] at few ⊢
    refine (searchTx site tools all start lt (by omega) now).bind ?_
    clear now
    rintro ⟨pc, w, mid⟩ ⟨⟨⟨regs, w25⟩, held, x, F'', now⟩, ⟨rfl, new⟩ | ⟨rfl, j, old⟩⟩
    · dsimp only at regs w25 held now
      have w27 := regs.u27
      have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
      rv_run code'
      rw [show BitVec.ofNat 64 (16 * i) + 16#64 = BitVec.ofNat 64 (16 * (i + 1)) from
        (BitVec.ofNat_add ..).symm, ite_congr (propext (last_row (by omega) (by omega)))
        (fun _ => rfl) fun _ => rfl]
      refine name_regs fun v regs' => ?_
      have v25 : v 25 = d + BitVec.ofNat 64 (16 * (i + 1)) := by subst regs'; rfl
      replace held : EarlyHeld r c y v mid := by subst regs'; exact held.turn rfl rfl
      replace regs := regs.after (w := v) (by
        subst regs'
        clear w25 w27
        rv_keeps)
      clear regs' w25 w27 code'
      by_cases more : i + 1 < b.txs.val.length
      · rw [ite_eq_right (by omega)]
        refine (ih more (by omega) ⟨⟨regs, v25⟩, held, x, F'', now⟩ (by omega)).mono ?_
        rintro out (⟨⟨at_, regs, held, F₁, now⟩, none⟩ | ⟨⟨at_, regs, held, F₁, now⟩, some⟩)
        · refine .inl ⟨⟨at_, regs, held, F₁, now.less (by omega)⟩, fun z k le => ?_⟩
          rcases Nat.eq_or_lt_of_le le with rfl | le
          · exact new k (Nat.zero_le _)
          · exact none z k le
        · exact .inr ⟨⟨at_, regs, held, F₁, now.less (by omega)⟩, some⟩
      · rw [ite_eq_left (by omega)]
        refine (searchHeight regs.early held now).mono ?_
        rintro out ⟨at_, regs, held, F₁, now⟩
        refine .inl ⟨⟨at_, regs, held, F₁, now.less (by omega)⟩, fun z k le => ?_⟩
        rcases Nat.eq_or_lt_of_le le with rfl | le
        · exact new k (Nat.zero_le _)
        · rintro ⟨small, -⟩
          omega
    · exact .done (.inr ⟨⟨rfl, regs.early, held, F'', now.forget.less (by omega)⟩, i, j, old⟩)

set_option maxRecDepth 65536 in
/-- The function finds an old output exactly if the block breaks the rule. -/
theorem searchBlock (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + outputTotal b.txs.val * V.cost ≤ total) (regs : EarlyRegs r u)
    (held : EarlyHeld r c y u heap) (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 934#64, u, heap⟩ fun out =>
      EarlyAt site lib cell none 1202#64 (spent + outputTotal b.txs.val * V.cost) []
          (HeightHeld r c y rest) out ∧ CreatesNoUnspent s.utxos b.txs.val ∨
        EarlyAt site lib cell none 1032#64 (spent + outputTotal b.txs.val * V.cost) []
          (EarlyHeld r c y) out ∧ ¬CreatesNoUnspent s.utxos b.txs.val := by
  obtain ⟨⟨shown, fixed⟩, d, first, last, room, -⟩ :=
    VectorAt.frozen site.ready.txs now.state.over.same
  have start : readLE m (r 11 + 80#64) 8 = d :=
    (site.ready.txs.header.first now.state.over.same 8 (by decide)).symm.trans first
  obtain ⟨u2, -, u24, -, -⟩ := id regs
  obtain ⟨-, inverse, -⟩ := (site.ready.inverses.frozen now.state.over.same).words
  obtain ⟨perOutput, -, value⟩ := inverse
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  have empty : d + BitVec.ofNat 64 (16 * b.txs.val.length) = d ↔ b.txs.val.length = 0 := by
    have := last_row (d := d) (z := b.txs.val.length) (k := 0) (by omega) (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero] at this
  rw [ite_congr (propext empty) (fun _ => rfl) fun _ => rfl]
  clear empty
  by_cases none : b.txs.val.length = 0
  · rw [ite_eq_left none]
    refine name_regs fun w regs' => ?_
    refine (searchHeight (y := y) (regs.after ?_) ?_ now).mono ?_
    · subst regs'
      clear u2 u24
      rv_keeps
    · subst regs'
      exact held.turn rfl rfl
    rintro out ⟨at_, regs, held, F₁, now⟩
    refine .inl ⟨⟨at_, regs, held, F₁, now.less (by omega)⟩, createsNone_iff.2 ?_⟩
    rintro z k ⟨small, -⟩
    omega
  · rw [ite_eq_right none]
    rv_run code' 96
    refine name_regs fun w regs' => ?_
    refine (searchRest (y := y) (i := 0) site tools all start room (by omega) few
      ⟨⟨⟨regs.after ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, x, F', now⟩).mono ?_
    · subst regs'
      clear u2 u24
      rv_keeps
    · subst regs'
      rv_fact
    · subst regs'
      rfl
    · subst regs'
      rfl
    · subst regs'
      rw [Nat.mul_zero, BitVec.add_zero]
      rfl
    · subst regs'
      exact held.turn rfl rfl
    rintro out (⟨at_, none⟩ | ⟨at_, z, k, old⟩)
    · exact .inl ⟨at_, createsNone_iff.2 fun z k => none z k (Nat.zero_le _)⟩
    · exact .inr ⟨at_, fun none => createsNone_iff.1 none z k old⟩

/-- The function rejects the block here exactly if it breaks BIP30. -/
theorem connectOld (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + outputTotal b.txs.val * V.cost ≤ total) (regs : EarlyRegs r u)
    (held : EarlyHeld r c b.header.hash u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 862#64, u, heap⟩ fun out =>
      EarlyAt site lib cell none 1202#64 (spent + outputTotal b.txs.val * V.cost) []
          (HeightHeld r c b.header.hash rest) out ∧
            (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) ∨
        EarlyAt site lib cell none 1032#64 (spent + outputTotal b.txs.val * V.cost) []
          (EarlyHeld r c b.header.hash) out ∧
            ¬(bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) := by
  refine (connectRepeat site tools regs held now).bind ?_
  clear regs held now
  rintro ⟨pc, w, mid⟩ (⟨⟨rfl, regs, held, F'', now⟩, yes⟩ | ⟨⟨at_, regs, held, F'', now⟩, no⟩)
  · refine (searchBlock site tools all few regs held now).mono ?_
    rintro out (⟨at_, none⟩ | ⟨at_, some⟩)
    · exact .inl ⟨at_, fun _ => none⟩
    · exact .inr ⟨at_, fun rule => some (rule yes)⟩
  · exact .done (.inl ⟨⟨at_, regs, held, F'', now.forget.less (by omega)⟩,
      fun yes => absurd yes no⟩)

end BtcLean.Impl.ISA.RV64.Chain
