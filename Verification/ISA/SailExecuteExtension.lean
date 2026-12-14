import SailExecute

/-!
  # Extending the certified Execute images for later calls

  Later instructions reuse the Step method and pass through new
  linked images. Include the original family unchanged and permit
  the additional methods under the same data-access policy.

  Checked claims:
  * Every earlier trace remains checked under the extension.
  * The caller, engine, parser and ordered items remain available.
  * The original runtime accepts each restricted conversion request.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

/-- The extension includes every image already used by the push loop. -/
def ExecSubset (family : Word → Array (BitVec 8) → Prop) : Prop :=
  ∀ a code, ExecuteImages a code → family a code

variable {family : Word → Array (BitVec 8) → Prop}
  {protect : Word → Prop} {link kind ptr : Word}

/-- A restriction to any family of images only removes executable addresses. -/
theorem images_within (p : Permissions) (family : Word → Array (BitVec 8) → Prop) :
    (withinImages p family).Within p := by
  refine ⟨?_, fun _ h => h, fun _ h => h⟩
  rintro _ ⟨_, _, _, ex, _⟩
  exact ex

/-- Every permitted fetch in the push loop is permitted in the extension. -/
theorem ExecSubset.within (sub : ExecSubset family) (p : Permissions) :
    (executeOnly p).Within (withinImages p family) := by
  refine ⟨?_, fun _ h => h, fun _ h => h⟩
  rintro _ ⟨base, text, member, ex⟩
  exact ⟨base, text, sub _ _ member, ex⟩

/-- The same checked instructions can be reused when subsequent
calls require additional executable images. -/
theorem ExecSubset.narrow (sub : ExecSubset family)
    (path : CheckedTrace (executeOnly p) s t) :
    CheckedTrace (withinImages p family) s t :=
  path.mono (sub.within p)

/-- An earlier executable symbol stays executable in the extension. -/
theorem ExecSubset.member (sub : ExecSubset family) (mem : ExecuteImages a code)
    (h : TextAccess p a code.size) : TextAccess (withinImages p family) a code.size :=
  member_access (sub a code mem) h

private theorem extendText (sub : ExecSubset family)
    (h : TextAccess (executeOnly p) a n) : TextAccess (withinImages p family) a n :=
  ⟨h.1, h.2.mono (sub.within p).1⟩

private theorem extendLoaded (sub : ExecSubset family)
    (h : NewEngine.Loaded live old m a code (TextAccess (executeOnly p) a code.size)) :
    NewEngine.Loaded live old m a code (TextAccess (withinImages p family) a code.size) :=
  ⟨h.1, extendText sub h.2.1, h.2.2⟩

/-- The linked constructor retains its frame and executable access. -/
theorem ExecSubset.setup (sub : ExecSubset family) (h : Setup p live old m) :
    Setup (withinImages p family) live old m := by
  have env := execute_setup h
  exact ⟨extendLoaded sub env.engine, extendLoaded sub env.jump, extendLoaded sub env.allocator,
    env.engineType, env.pairType, env.flag, env.protectedFlag, env.separate, env.disabled,
    env.frame, env.read, env.write, env.aligned⟩

/-- Execute, its loop and Step remain loaded in the extended family. -/
theorem ExecSubset.images (sub : ExecSubset family) (h : Images p live old m) :
    Images (withinImages p family) live old m := by
  have e := execute_images h
  exact ⟨extendLoaded sub e.wrapper, extendLoaded sub e.loop, extendLoaded sub e.method⟩

/-- The parser keeps the same executable images, guard and tables. -/
theorem ExecSubset.parser (sub : ExecSubset family) (h : ParserImage p live m old g) :
    ParserImage (withinImages p family) live m old g := by
  have e := execute_parser h
  exact ⟨extendLoaded sub e.parser, extendLoaded sub e.next, e.guard, e.apart, e.room,
    e.pointer, e.records, e.hits, e.tables⟩

/-- The same parser input and nested frames are available after extension. -/
theorem ExecSubset.input (sub : ExecSubset family) (h : ParseInput p live m old g data cap bytes) :
    ParseInput (withinImages p family) live m old g data cap bytes := by
  have a := (execute_input h).access
  exact ⟨⟨⟨extendText sub a.layout.parser, a.layout.separate, a.layout.read,
    a.layout.write, a.layout.aligned, extendText sub a.layout.next,
    a.layout.away, a.layout.spill, a.layout.reload⟩, a.guard, a.guardFrame, a.guardSpill,
    a.tables, a.spill, a.separate, a.barrier, a.flag, a.flagSpill, a.lookup⟩,
    h.outside, h.backing, h.contents, h.fits, h.limit, h.valid⟩

/-- The dispatch frame retains its exact original data permissions. -/
theorem ExecSubset.dispatch (_ : ExecSubset family) (h : DispatchStack p live old vm main) :
    DispatchStack (withinImages p family) live old vm main :=
  ⟨h.read, h.write, h.aligned, h.outside, h.engine, h.item⟩

/-- Both stacks and the returned engine keep their full byte model. -/
theorem ExecSubset.success (_ : ExecSubset family)
    (h : NewEngine.Success p live old vm pair m r script len cap main alt s) :
    NewEngine.Success (withinImages p family) live old vm pair m r script len cap main alt s := by
  obtain ⟨pc, top, thread, val, valid, ok, err, slots, backup, frame⟩ := h
  exact ⟨pc, top, thread, val, valid, ok, err, slots, backup, frame.engine, frame.array,
    frame.bytes, frame.unlocking, frame.locking, frame.pairSlot, frame.vmSlot,
    frame.saved, frame.kept⟩

/-- Ordered stack items retain the same slice headers and payload reads. -/
theorem ExecSubset.items (_ : ExecSubset family)
    (h : PushItems p live m old main data n tokens heap) :
    PushItems (withinImages p family) live m old main data n tokens heap := by
  intro i hi
  obtain ⟨header, payload, active⟩ := h i hi
  refine ⟨header, payload, ?_⟩
  intro pos
  have item := active pos
  exact ⟨item.access, item.backing, item.outside, item.limit, item.contents⟩

/-- The original responder handles all conversions reached under restricted fetches. -/
theorem ExecSubset.runtime (_ : ExecSubset family)
    (h : NewEngine.Runtime p respond protect s) :
    NewEngine.Runtime (withinImages p family) respond protect s :=
  fun call path => h call (path.mono (images_within p family))

/-- A reached conversion with restricted fetches is also a conversion
under the original permissions, with the same copied error. -/
theorem ExecSubset.viaConversion (_ : ExecSubset family)
    (h : Execute.ViaConversion (withinImages p family) protect respond link kind ptr len s t) :
    Execute.ViaConversion p protect respond link kind ptr len s t := by
  obtain ⟨call, back, before, addr, mapped, ex, pc, ty, read, fields, ret, abi, copy, tail⟩ := h
  have allow := images_within p family
  exact ⟨call, back, before.mono allow, addr, mapped, ⟨ex.1, ex.2.mono allow.1⟩,
    pc, ty, read, fields, ret, abi, copy, tail.mono allow⟩

/-- Forgetting the Sail witness leaves the very same checked local execution. -/
theorem execute_trace (path : Relation.ReflTransGen (PairedIn p family) s t) :
    CheckedTrace p s t := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨_, _, _, checked, _⟩ := step
    exact ih.tail checked

/-- Every original Execute image lies in the part of the live set
preserved across a conversion, including both adjacent wrapper symbols. -/
theorem execute_safe (env : Setup p live old m) (support : StackSetup p live old m)
    (image : ParserImage p live m old g) (images : Images p live old m)
    (op : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (regions : ∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n) :
    ∀ a code, ExecuteImages a code → Span protect a code.size := by
  have keep {b : Word} {text : Array (BitVec 8)}
      (h : NewEngine.Loaded live old m b text (TextAccess p b text.size)) :
      Span protect b text.size :=
    regions _ _ h.2.2.1 h.2.2.2
  intro a text member
  cases member
  · refine ⟨by decide +kernel, ?_⟩
    intro j hj
    by_cases lo : j < 80
    · exact (keep images.wrapper).2 j lo
    have eq : btcdRV64ExecuteLoopBase + BitVec.ofNat 64 (j - 80) =
        btcdRV64ExecuteBase + BitVec.ofNat 64 j := by
      rw [show btcdRV64ExecuteLoopBase = btcdRV64ExecuteBase + BitVec.ofNat 64 80 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
    rw [← eq]
    have len : executeText.size = 160 := by decide +kernel
    have size : btcdRV64ExecuteLoop.size = 80 := by decide +kernel
    exact (keep images.loop).2 _ (by omega)
  · exact keep images.method
  · exact keep image.next
  · exact keep op
  · exact keep dispatch
  · exact keep env.engine
  · exact keep image.parser
  · exact keep env.jump
  · exact keep env.allocator
  · exact keep support.jump
  · exact keep support.allocator

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_trace
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_safe
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.images_within
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.within
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.narrow
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.member
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.setup
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.parser
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.input
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.dispatch
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.success
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.items
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.runtime
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.viaConversion

end BtcLean.Impl.ISA.RV64.SailCheck
