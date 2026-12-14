import SailExecuteText

/-!
  # Restricting RV64 btcd pushes to the certified images

  The constructor owns access to the same data as before. Only the
  executable address set shrinks, and every required symbol remains.

  Checked claims:
  * The constructor, parser and dispatcher accept restricted fetches.
  * All original table, source and stack access remains available.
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

/-- Restrict instruction fetches without removing any data authority. -/
abbrev executeOnly (p : Permissions) := withinImages p ExecuteImages

/-- Limiting fetches to the certified family gives a subpermission. -/
theorem execute_within (p : Permissions) : (executeOnly p).Within p := by
  refine ⟨?_, fun _ h => h, fun _ h => h⟩
  rintro _ ⟨_, _, _, ex, _⟩
  exact ex

/-- A loaded member remains executable under the restriction. -/
theorem execute_member (member : ExecuteImages a code)
    (loaded : NewEngine.Loaded live old m a code (TextAccess p a code.size)) :
    NewEngine.Loaded live old m a code (TextAccess (executeOnly p) a code.size) :=
  ⟨loaded.1, member_access member loaded.2.1, loaded.2.2⟩

/-- The constructor and both of its newobject entry images are retained. -/
theorem execute_setup (env : Setup p live old m) : Setup (executeOnly p) live old m :=
  ⟨execute_member .constructor env.engine, execute_member .newJump env.jump,
    execute_member .object env.allocator, env.engineType, env.pairType, env.flag,
    env.protectedFlag, env.separate, env.disabled, env.frame, env.read, env.write, env.aligned⟩

/-- The two makeslice calls use the same executable trampoline and runtime entry. -/
theorem execute_stacks (h : StackSetup p live old m) : StackSetup (executeOnly p) live old m :=
  ⟨execute_member .sliceJump h.jump, execute_member .slice h.allocator, h.element⟩

/-- The parser and Next both belong to the image family. -/
theorem execute_parser (h : ParserImage p live m old g) :
    ParserImage (executeOnly p) live m old g :=
  ⟨execute_member .parser h.parser, execute_member .token h.next, h.guard, h.apart, h.room,
    h.pointer, h.records, h.hits, h.tables⟩

/-- The parser's represented input and its data permissions do not change. -/
theorem execute_input (h : ParseInput p live m old g data cap bytes) :
    ParseInput (executeOnly p) live m old g data cap bytes := by
  have a := h.access
  exact ⟨⟨⟨member_access .parser a.layout.parser, a.layout.separate, a.layout.read,
    a.layout.write, a.layout.aligned, member_access .token a.layout.next,
    a.layout.away, a.layout.spill, a.layout.reload⟩, a.guard, a.guardFrame, a.guardSpill,
    a.tables, a.spill, a.separate, a.barrier, a.flag, a.flagSpill, a.lookup⟩,
    h.outside, h.backing, h.contents, h.fits, h.limit, h.valid⟩

/-- The nested dispatcher retains its complete frame and data access. -/
theorem execute_dispatch (h : DispatchStack p live old vm main) :
    DispatchStack (executeOnly p) live old vm main :=
  ⟨h.read, h.write, h.aligned, h.outside, h.engine, h.item⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_within
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_member
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_setup
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_stacks
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_parser
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_input
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_dispatch

end BtcLean.Impl.ISA.RV64.SailCheck
