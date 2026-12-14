import SailExecuteReturnDrop

/-!
  # Pairing RV64 Execute from PopBool to the public return

  CheckErrorCondition either returns nil immediately or converts
  ErrEvalFalse using the original runtime. The verified Execute loop
  and wrapper then return that same interface through the saved link.

  Checked claims:
  * The final error conversion is present exactly on the false branch.
  * Both branches return the checked public result, including depth.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup Clear StackClear Runtime)
open Execute (RejectLive PoppedStack PushReturned SavedCalls base Images CheckImages DropImages)
open Core.Heap (Preserved)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm ra : Word} {respond : State → Option State} {t : State}
  {bytes : List UInt8} {n : Nat} {result : Bool}

/-- CheckErrorCondition reaches the loop's saved link with its actual
error interface. The wrapper retires the return to the original caller. -/
def PairedAnswer (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm ra g : Word) (depth : Nat) (result : Bool) (t : State) : Prop :=
  ∃ u, Execute.PushChecked live m old vm ra g depth result u ∧
    (if result then PairedReturnIn p ReturnImages t (· = u)
     else ∃ keep, RejectLive live keep old vm ∧
       PairedConversion p ReturnImages keep respond (btcdRV64CheckErrorConditionBase + 340)
         10 0x5ae763 44 t u) ∧
    PairedReturnIn p ReturnImages u (PushReturned live m old vm ra g depth result)

/-- A paired pop with a nil error reaches the actual Execute return
with the matching Boolean and one fewer occupied stack slot. -/
theorem paired_answer (ramOK : UserRAM p) (text : ReturnText p live old t.mem)
    (obs : PoppedStack heap (base old) vm (r 27) n result t)
    (calls : SavedCalls heap (base old) vm ra) (kept : Preserved live old 296 m heap)
    (engine : NewEngine.Allocated (withinImages p ReturnImages) live old vm 440)
    (env : Setup (withinImages p ReturnImages) live old m)
    (images : Images (withinImages p ReturnImages) live old m)
    (checks : CheckImages (withinImages p ReturnImages) live old m)
    (drop : DropImages (withinImages p ReturnImages) live old m)
    (ctx : NewEngine.Parsing (withinImages p ReturnImages) live m old (r 27) (r 10) bytes)
    (free : StackClear live old) (clear : Clear old vm 440) (link : ra &&& ~~~1 = ra)
    (reject : PoppedStack heap (base old) vm (r 27) n false t →
      ∃ keep, RejectLive live keep old vm ∧ Runtime p respond keep t) :
    PairedAnswer p live respond m old vm ra (r 27) n result t := by
  have read := Execute.region ctx.access.layout.read env.read
  have align := Execute.aligned ctx.access.layout.read ctx.access.layout.aligned
  cases result
  · obtain ⟨keep, regions, runtime⟩ := reject obs
    obtain ⟨u, box, answer⟩ := obs.reject calls kept engine env checks drop ctx free clear
      regions (return_extends.runtime runtime)
    obtain ⟨run, loaded⟩ := paired_conversion ramOK return_gap text.1
      (text.2 keep regions.outside) box (by rw [answer.1]; decide)
    exact ⟨u, answer, ⟨keep, regions, run⟩, paired_end ramOK return_gap loaded
      (answer.finish images read align link)⟩
  obtain ⟨before, u, path, ret, last, answer⟩ :=
    obs.accept calls kept engine clear free checks read align
  have checked : Returns (withinImages p ReturnImages) t (· = u) :=
    ⟨before, u, path, ret, last, rfl⟩
  exact ⟨u, answer, paired_end ramOK return_gap text.1 checked,
    paired_end ramOK return_gap (text.1.after (path.tail last))
      (answer.finish images read align link)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_answer

end BtcLean.Impl.ISA.RV64.SailCheck
