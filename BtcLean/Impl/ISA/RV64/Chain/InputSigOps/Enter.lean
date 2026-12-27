import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Next

/-!
# The start of the loop in Core's witness count for an input

Checked claims:

* `inputEnter`: the function enters its loop with an empty vector and the cursor
  at the start of the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell s stop : Word} {c n : Nat} {sig lock rest data : List UInt8}
  {witness : List (List UInt8)} {flags : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem inputEnter (site : InputSite p lib H r flags sig lock s witness m)
    (text : BytesAt p b sig m)
    (place : ScriptPlaced (r 10) b sig.length m) (stop_ : stop = b + BitVec.ofNat 64 sig.length)
    {t : State} (now : InputPushes p lib H cell r m t) :
    Leads p lib t (InputWalk p lib H cell r sig m stop sig) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, ⟨u2, u8, u9, u18, u21, kept⟩, u19, saved, held⟩ := now
  dsimp only at at_ u2 u8 u9 u18 u21 kept u19 saved held
  subst at_
  have stack := site.stack
  have taken := site.taken
  have object := site.sigAt.object.shown
  have limit : sig.length < 2 ^ 30 := site.sigSmall.trans_lt (by decide)
  have before := held.same
  have textNow := text.frozen before
  have place := place.kept site.sigAt.object before
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have empty := held.vector
  have savedAt := fun _ : Unit => saved
  -- The state at the end test after the prologue of the loop.
  have ready (mid : Memory) (stores : Changes [(r 2 - 192#64, 8), (r 2 - 160#64, 24)] heap mid)
      (cursor : readLE mid (r 2 - 192#64) 8 = b) (first : readLE mid (r 2 - 160#64) 8 = 0#64)
      (last : readLE mid (r 2 - 152#64) 8 = 0#64) (edge : readLE mid (r 2 - 144#64) 8 = 0#64) :
      InputSaved p lib cell r mid ∧ ByteVector p H (r 2 - 184#64) [] 0#64 0 mid ∧
        TokenWalk p H (r 2 - 4416#64, 4416) (r 2 - 192#64) (r 2 - 160#64) stop sig m sig [] b 0#64
          0 mid := by
    have same := changes_frozen (p := p) stores (by simpa using ⟨by region, by region⟩)
    have step := Since.changes (H := H) stores (by
      simpa using ⟨taken_part mine (by region), taken_part mine (by region)⟩)
    refine ⟨saved.copied same (changes_copy stores (by simpa using ⟨by region, by region⟩)),
      vector_still empty (changes_copy stores (by simpa using ⟨by region, by region⟩)),
      ⟨vector_empty first (by rv_fact) (by rv_fact), fun x hit => absurd hit (Nat.not_lt_zero _),
        (held.since.trans step (by simp) (by simpa using
          ⟨.inl (by region), .inl (by region)⟩)).less (Nat.zero_le _), before.trans same⟩,
      cursor, textNow.frozen same, stop_, rfl, by simp⟩
  have finish {t : State} {mid : Memory} (saved : InputSaved p lib cell r mid)
      (empty : ByteVector p H (r 2 - 184#64) [] 0#64 0 mid)
      (walk : TokenWalk p H (r 2 - 4416#64, 4416) (r 2 - 192#64) (r 2 - 160#64) stop sig m sig [] b
        0#64 0 mid) (done : InputNext cell stop r sig mid t) :
      InputWalk p lib H cell r sig m stop sig t := by
    obtain ⟨at_, h11, regs, same⟩ := done
    refine ⟨at_, h11, regs, ?_, ?_, ?_⟩ <;> rw [same]
    · exact saved
    · exact empty
    · exact ⟨_, _, _, _, walk⟩
  have code' := saved.code .countWitnessSigOps
  have empty := fun _ : Unit => empty
  clear held
  rcases place with ⟨size, short, start⟩ | ⟨size, start⟩
  · replace start := fun _ : Unit => start
    rv_run code' 266 292 326
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 266 292 326
    rv_run code' 292 326
    refine leads_pause (known := fun mid => Changes [(r 2 - 192#64, 8), (r 2 - 160#64, 24)] heap mid
      ∧ readLE mid (r 2 - 192#64) 8 = r 10 ∧ readLE mid (r 2 - 160#64) 8 = 0#64 ∧
      readLE mid (r 2 - 152#64) 8 = 0#64 ∧ readLE mid (r 2 - 144#64) 8 = 0#64)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro mid ⟨stores, cursor, first, last, edge⟩
    rw [toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rw [start ()] at cursor
    obtain ⟨saved, empty, walk⟩ := ready mid stores cursor first last edge
    rw [← start ()] at stop_
    subst stop_
    refine (inputInline (rest := sig) (ptr := b) saved.code ?_ ?_ (by rv_fact) short
      (by rw [start ()]) textNow.room).mono fun _ => finish saved empty walk
    · constructor <;> rv_fact
    · rw [← start ()]
      rv_fact
  · rv_run code' 266 292 326
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rv_run code' 266 292 326
    rv_run code' 292 326
    refine leads_pause (known := fun mid => Changes [(r 2 - 192#64, 8), (r 2 - 160#64, 24)] heap mid
      ∧ readLE mid (r 2 - 192#64) 8 = b ∧ readLE mid (r 2 - 160#64) 8 = 0#64 ∧
      readLE mid (r 2 - 152#64) 8 = 0#64 ∧ readLE mid (r 2 - 144#64) 8 = 0#64)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro mid ⟨stores, cursor, first, last, edge⟩
    rw [toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    have startNow : readLE mid (r 10) 8 = b := by
      have := site.sigAt.object.first (changes_frozen (p := p) stores
        (by simpa using ⟨by region, by region⟩)) 8 (by decide)
      rw [this]
      exact start
    obtain ⟨saved, empty, walk⟩ := ready mid stores cursor first last edge
    subst stop_
    refine (inputBlock (rest := sig) (ptr := b) saved.code object ?_ (by rv_fact) (by rv_fact)
      (by omega) startNow rfl textNow.room).mono fun _ => finish saved empty walk
    constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
