import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Round

/-!
# The start of the redeem script walk

Before its loop, `CScript::GetSigOpCount(const CScript&)` sets its cursor to the
first byte of the script that spends and clears the vector for the push data.

Checked claims:

* `vector_empty`: three null pointers are a vector without bytes.
* `redeemEnter`: the function reaches its loop with the whole script in front.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d s : Word} {c : Nat} {lock sig rest data : List UInt8} {m mid heap : Memory}

/-- A vector without a block. -/
theorem vector_empty {a : Word} (first : readLE heap a 8 = 0#64)
    (last : readLE heap (a + 8#64) 8 = 0#64) (edge : readLE heap (a + 16#64) 8 = 0#64) :
    ByteVector p H a [] 0#64 0 heap where
  first := first
  last := last
  edge := edge
  fit := Nat.le_refl 0
  small := Nat.zero_le _
  wrap := by decide
  own := ⟨⟨Nat.mod_one _, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
    by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  live := .inl ⟨rfl, rfl⟩
  same i lt := absurd lt (Nat.not_lt_zero i)

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem redeemEnter {stop s : Word} (site : RedeemSite p H r lock sig m)
    (saved : RedeemSaved p lib cell r heap) (old : Changes [(r 2 - 4368#64, 4368)] m heap)
    (u2 : u 2 = r 2 - 160#64) (u8 : u 8 = r 11) (u22 : u 22 = cell)
    (kept : Keeps [3, 4, 24, 25, 26, 27] u r) (text : BytesAt p s sig m)
    (place : ScriptPlaced (r 11) s sig.length m) (stop_ : stop = s + BitVec.ofNat 64 sig.length) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 48#64, u, heap⟩
      (RedeemWalk p lib H cell r sig m stop sig) := by
  obtain ⟨link, stack, taken, lockAt, sigAt, small, room⟩ := site
  have limit : sig.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
  have before := changes_frozen (p := p) old (by simpa using stack.write)
  have textNow := text.frozen before
  have place := place.kept sigAt.object before
  have object := sigAt.object.shown
  have code' := saved.code .redeemSigOpCount
  have oldAt := fun _ : Unit => old
  have savedAt := fun _ : Unit => saved
  -- The state at the end test after the prologue of the loop.
  have ready (mid : Memory) (stores : Changes [(r 2 - 152#64, 32)] heap mid)
      (cursor : readLE mid (r 2 - 152#64) 8 = s) (first : readLE mid (r 2 - 144#64) 8 = 0#64)
      (last : readLE mid (r 2 - 136#64) 8 = 0#64) (edge : readLE mid (r 2 - 128#64) 8 = 0#64) :
      RedeemSaved p lib cell r mid ∧
        TokenWalk p H (r 2 - 4368#64, 4368) (r 2 - 152#64) (r 2 - 144#64) stop sig m sig [] s 0#64
          0 mid := by
    have same := changes_frozen (p := p) stores (by simpa using by region)
    have all : Changes [(r 2 - 4368#64, 4368)] m mid :=
      (oldAt ()).trans (changes_parts stores (by simpa using by region))
    refine ⟨saved.copied same (changes_copy stores (by simpa using by region)),
      ⟨vector_empty first (by rv_fact) (by rv_fact), fun x hit => absurd hit (Nat.not_lt_zero _),
        (Since.changes all (by simpa using taken)).less (Nat.zero_le _), before.trans same⟩,
      cursor, textNow.frozen same, stop_, rfl, by simp⟩
  have finish {t : State} {mid : Memory} (saved : RedeemSaved p lib cell r mid)
      (walk : TokenWalk p H (r 2 - 4368#64, 4368) (r 2 - 152#64) (r 2 - 144#64) stop sig m sig [] s
        0#64 0 mid) (done : RedeemNext cell stop r sig mid t) :
      RedeemWalk p lib H cell r sig m stop sig t := by
    obtain ⟨at_, h11, regs, same⟩ := done
    refine ⟨at_, h11, regs, ?_, ?_⟩ <;> rw [same]
    · exact saved
    · exact ⟨_, _, _, _, walk⟩
  clear old
  rcases place with ⟨size, short, start⟩ | ⟨size, start⟩
  · replace start := fun _ : Unit => start
    rv_run code' 58 86 126
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd short no
    rv_run code' 58 86 126
    rv_run code' 86 126
    refine leads_pause (known := fun mid => Changes [(r 2 - 152#64, 32)] heap mid ∧
      readLE mid (r 2 - 152#64) 8 = r 11 ∧ readLE mid (r 2 - 144#64) 8 = 0#64 ∧
      readLE mid (r 2 - 136#64) 8 = 0#64 ∧ readLE mid (r 2 - 128#64) 8 = 0#64)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro mid ⟨stores, cursor, first, last, edge⟩
    rw [toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rw [start ()] at cursor
    obtain ⟨saved, walk⟩ := ready mid stores cursor first last edge
    rw [← start ()] at stop_
    subst stop_
    refine (redeemDirect (rest := sig) (ptr := s) saved.code ?_ ?_ (by rv_fact) short
      (by rw [start ()]) textNow.room).mono fun _ => finish saved walk
    · constructor <;> rv_fact
    · rw [← start ()]
      rv_fact
  · rv_run code' 58 86 126
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 58 86 126
    rv_run code' 86 126
    refine leads_pause (known := fun mid => Changes [(r 2 - 152#64, 32)] heap mid ∧
      readLE mid (r 2 - 152#64) 8 = s ∧ readLE mid (r 2 - 144#64) 8 = 0#64 ∧
      readLE mid (r 2 - 136#64) 8 = 0#64 ∧ readLE mid (r 2 - 128#64) 8 = 0#64)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro mid ⟨stores, cursor, first, last, edge⟩
    rw [toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    obtain ⟨saved, walk⟩ := ready mid stores cursor first last edge
    subst stop_
    have startNow : readLE mid (r 11) 8 = s := by
      have := sigAt.object.first (changes_frozen (p := p) stores (by simpa using by region)) 8
        (by decide)
      rw [this]
      exact start
    refine (redeemBlock (rest := sig) (ptr := s) saved.code object ?_ (by rv_fact) (by rv_fact)
      (by omega) startNow rfl textNow.room).mono fun _ => finish saved walk
    constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
