import BtcLean.Impl.ISA.X86.ExecutePostDrop

/-!
  # Calling the final x86-64 Script check

  The Step return and loop test are common to plain scripts that
  finish with a single item. The OP_0 case reaches this point with
  the nil slice pushed by the checked handler.

  Checked claims:
  * Step returns done and nil after dropping the alternate stack.
  * The execution loop calls CheckErrorCondition on the saved engine.
  * On a single OP_0, the only external transition since the public
    Execute entry copies the discarded error 28.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (completedStep)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt bp ra g buf len capacity : Word} {s t : State}
  {respond : State → Option State} {f : Flags} {pk : List UInt8}

/-- A successful Step returns done to the loop after completing
the locking script. The stack item is still present. -/
def StepDone (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g buf len capacity : Word) (t : State) : Prop :=
  t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = child old + 384 ∧
  t.regs 5 = child old + 400 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧
  StepData live m old vm main bp ra buf len capacity 2 t.mem

/-- For a plain second script the Step continuation ignores the
drop error and returns done and nil with the completed engine. -/
theorem Dropped.finish (req : Dropped protect heap (child old) fs (r 14) t)
    (data : StepData live m old vm main bp ra buf len capacity 1 t.mem)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440) :
    Returns p t (fun u => StepDone live m old fs vm main bp ra (r 14) buf len capacity u ∧
      u.mem = completedStep t.mem vm) := by
  have engine := (returnedFrame h).engine
  have result := data.complete engine clear (itemEngine h)
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, _⟩ := req
  dsimp only at addr top thread seg lo hi data result
  subst pc tls
  obtain ⟨⟨_, _, _, _, _, link, base, saved⟩, plain, _, _, kept⟩ := data
  have image := images.method.after kept
  obtain ⟨before, u, path, ret, last, dest, stack, bp', tg, segment, l, u', same,
    done, nil, zero⟩ :=
    resumeStep (f := flags) (fs := fs) image.1 image.2.1 (engine.apart image.2.2.1)
      (region ctx.access.layout.read env.read) engine.1.2.1 engine.2.1 (separate clear)
      top saved plain base link
  exact ⟨before, u, path, ret, last, ⟨dest, stack, bp', tg.trans thread, segment,
    l.trans lo, u'.trans hi, done, nil, zero, same.symm ▸ result⟩, same⟩

/-- The final condition call receives the original engine, a true
final flag and the single item left by the script. -/
def AtCondition (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g buf len capacity : Word) (t : State) : Prop :=
  t.pc = btcdAMD64CheckErrorConditionBase ∧ t.regs 4 = child old + 376 ∧
  t.regs 5 = child old + 400 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = vm ∧ t.regs 3 = 1 ∧
  FinalData live m old vm main bp ra buf len capacity t.mem

/-- The loop consumes the done flag, reloads its original receiver
and calls CheckErrorCondition with the final flag set. -/
theorem StepDone.check (h : StepDone live m old fs vm main bp ra (r 14) buf len capacity t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (free : StackClear live old) :
    CheckedArrives p t (fun u => AtCondition live m old fs vm main bp ra (r 14) buf len capacity u ∧
      u.mem = checkCall t.mem (child old)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, done, nil, _, data⟩ := h
  dsimp only at addr top base thread seg lo hi done nil data
  subst pc tls
  have result := data.call clear item free
  obtain ⟨⟨_, _, _, _, receiver, _⟩, _, _, _, kept⟩ := data
  have image := images.loop.after kept
  have layout := ctx.access.layout
  obtain ⟨initial, u, path, dest, stack, bp', tg, segment, l, u', ptr, final, same⟩ :=
    conditionCall (f := flags) (fs := fs) image.1 image.2.1
      (region layout.read env.read) (region layout.write env.write) top receiver done nil
  exact ⟨initial, u, path, ⟨dest, stack, bp'.trans base, tg.trans thread, segment,
    l.trans lo, u'.trans hi, ptr, final, same.symm ▸ result⟩, same⟩

/-- A single OP_0 reaches the final check with a nil slice after one
external conversion since the public Execute invocation. -/
theorem zeroCondition (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440) (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main)
    (size : r 3 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) u ∧
      AtCondition live m old fs vm main (r 5) ra (r 14) 0 0 0 u := by
  obtain ⟨t, path, req⟩ := zeroDropped ret env images ctx code stack free apart item drop
    regions.original regions.link size ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have data := req.zeroData success regions clear item free
  obtain ⟨_, u, run, _, last, done, _⟩ := req.finish data success env images ctx clear
  obtain ⟨_, v, tail, ready, _⟩ := done.check env images ctx clear item free
  exact ⟨v, path.append ((run.tail last).trans tail), ready⟩

end BtcLean.Impl.ISA.X86.Execute
