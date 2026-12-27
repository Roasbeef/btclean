import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Next

/-!
# The loop of Core's witness count for an input

Each round reads one token. The script only has pushes, so every call of the reader
succeeds and the vector gets the data of the push.

Checked claims:

* `inputSigOpsLoop`: the loop goes to the end of the script. Then the vector has the
  data of the last push.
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
/-- The call of the reader for one token. -/
theorem inputCall (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (saved : InputSaved p lib cell r heap)
    (empty : ByteVector p H (r 2 - 184#64) [] 0#64 0 heap) (regs : InputLoop cell r u)
    (u11 : u 11 = stop) (more : rest ≠ [])
    (walk : TokenWalk p H (r 2 - 4416#64, 4416) (r 2 - 192#64) (r 2 - 160#64) stop sig m rest data
      ptr b c heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 304#64, u, heap⟩ (Reached
      (coreRV64CountWitnessSigOpsBase + 316#64) fun q out => ∃ w, w 1 =
        coreRV64CountWitnessSigOpsBase + 316#64 ∧ w 12 = r 2 - 196#64 ∧ InputLoop cell r q ∧
        InputSaved p lib cell r out ∧ ByteVector p H (r 2 - 184#64) [] 0#64 0 out ∧
        TokenStep p H (r 2 - 4416#64, 4416) (r 2 - 192#64) (r 2 - 160#64) stop sig m rest w heap
          ⟨w 1, q, out⟩) := by
  have stack := site.stack
  have taken := site.taken
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := saved.code .countWitnessSigOps
  replace empty := fun _ : Unit => empty
  rv_run code' 316
  have room' : ∃ k, H.room m (k + sig.length) := by
    obtain ⟨k, all⟩ := site.room
    refine ⟨k, room_fewer (n := lock.length + 2 * sig.length +
      (witness.getLast?.getD []).length) ?_⟩
    unfold inputCost at all
    rwa [show k + sig.length + (lock.length + 2 * sig.length + (witness.getLast?.getD []).length) =
      k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  refine (leads_walk saved.host saved.callees cover walk ?_ ?_ ?_ ?_ taken site.sigSmall room'
    more).mono ?_
  · constructor <;> simp only [↓readPut] <;> first | decide | region
  · rv_fact
  · rv_fact
  · rv_fact
  rintro ⟨pc, q, out⟩ step
  obtain rfl := step.pc
  have top := step.top
  have copy := step.copy (r 2 - 104#64) 104
  have clear_ := step.copy (r 2 - 184#64) 24
  have fixed : Keeps CoreSha.saved q _ := step.kept
  have same := step.same
  simp only [↓readPut] at top copy clear_
  refine ⟨rfl, _, rfl, ?_, ?_, saved.copied same (copy ?_ ?_ ?_ ?_ ?_),
    vector_still (empty ()) (clear_ ?_ ?_ ?_ ?_ ?_), step⟩
  · rv_fact
  · constructor <;> (try dsimp only) <;> rv_fact
  all_goals region

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem inputRound (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (pushes : isPushOnly sig = true)
    (place : ScriptPlaced (r 10) b sig.length m) (stop_ : stop = b + BitVec.ofNat 64 sig.length)
    (more : rest ≠ []) {t : State} (now : InputWalk p lib H cell r sig m stop rest t) :
    Leads p lib t fun t => ∃ tail, tail.length < rest.length ∧
      InputWalk p lib H cell r sig m stop tail t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u11, regs, saved, empty, data, ptr, b', c, walk⟩ := now
  dsimp only at at_ u11 regs saved empty walk
  rw [ite_eq_right more] at at_
  subst at_
  refine (inputCall cover site saved empty regs u11 more walk).bind ?_
  rintro ⟨_, q, out⟩ ⟨pc, w, _, w12, regs, saved, empty, step⟩
  dsimp only at pc regs saved empty
  subst pc
  obtain ⟨-, -, -, -, -, held, next⟩ := step
  dsimp only at held next
  obtain ⟨spent, dataNow, d, e, few, held⟩ := held
  have some_ : pushOnlyLastData sig [] ≠ none := fun none => by
    rw [isPushOnly_eq_isSome sig [], none] at pushes
    exact absurd pushes (by decide)
  obtain ⟨tk, tail, less, -, -, -, next⟩ := next.resolve_left fun h => some_ h.2
  by_cases push : tk ≤ 0x60
  · rw [ite_eq_left push] at next
    obtain ⟨dataNext, ptrNext, d, e, walk⟩ := next
    have stack := site.stack
    have limit : sig.length < 2 ^ 30 := site.sigSmall.trans_lt (by decide)
    obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, kept⟩ := id regs
    have place := place.kept site.sigAt.object held.same
    have object := site.sigAt.object.shown
    have cursor := walk.cursor
    have code' := saved.code .countWitnessSigOps
    have close {t : State} (done : InputNext cell stop r tail out t) : ∃ tail,
        tail.length < rest.length ∧ InputWalk p lib H cell r sig m stop tail t := by
      obtain ⟨at_, h11, regs, same⟩ := done
      refine ⟨tail, less, at_, h11, regs, ?_, ?_, ?_⟩ <;> rw [same]
      · exact saved
      · exact empty
      · exact ⟨_, _, _, _, walk⟩
    replace empty := fun _ : Unit => empty
    rcases place with ⟨size, short, start⟩ | ⟨size, start⟩
    · replace start := fun _ : Unit => start
      rv_run code' 292 326
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun _ => ?_) fun no => absurd short no
      rw [← start ()] at stop_
      subst stop_
      refine (inputInline (rest := tail) saved.code ?_ (by rv_fact) (by rv_fact) short walk.stop
        walk.text.room).mono fun _ => close
      constructor <;> rv_fact
    · rv_run code' 292 326
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      subst stop_
      refine (inputBlock (rest := tail) saved.code object ?_ (by rv_fact) (by rv_fact) (by omega)
        start walk.stop walk.text.room).mono fun _ => close
      constructor <;> rv_fact
  · rw [ite_eq_right push] at next
    exact absurd next some_

/-- The loop goes to the end of the script. -/
theorem inputSigOpsLoop (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (pushes : isPushOnly sig = true)
    (place : ScriptPlaced (r 10) b sig.length m) (stop_ : stop = b + BitVec.ofNat 64 sig.length)
    {t : State} (now : InputWalk p lib H cell r sig m stop rest t) :
    Leads p lib t (InputWalk p lib H cell r sig m stop []) := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing rest t with
  | _ n ih =>
    by_cases more : rest = []
    · subst more
      exact .done now
    · refine (inputRound cover site pushes place stop_ more now).bind ?_
      rintro t ⟨tail, less, now⟩
      exact ih tail.length (size ▸ less) now rfl

end BtcLean.Impl.ISA.RV64.Chain
