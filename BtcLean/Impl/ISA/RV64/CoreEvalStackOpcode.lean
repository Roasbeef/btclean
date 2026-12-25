import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalRestart

/-!
  # Opcodes that work on the main stack on RV64

  Most opcodes read and change only the main stack. Their proofs do not have
  to mention the other parts of the state. This is possible because the loop
  can count the changes from the start of the handler and allow only changes
  to the payload and the main stack.

  Checked claims:
  * `StackRuns.opcode`: the simpler fact about such an opcode is enough for
    the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (separatorByte Special OnlyStack)
open BtcLean.Script (Context ExecState Opcode ScriptError SpendContext SigVersion)
open BtcLean.Secp256k1 (Point)

/-- The state in which the loop jumps to the handler of the opcode `op`, as
far as an opcode on the main stack needs it. The local variables of the loop
are now those of `E`. -/
structure AtStack {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (op : UInt8)
    (old : Word) (room : Nat) (data : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow)
    (s : ExecState) (u : State) : Prop where
  /-- The frame, the payload, the main stack and the storage. -/
  stage : Stage H S base start E mine k u.mem s.opCount old room data out cap rows []
  /-- The main stack of the reference. -/
  items : stackItems rows = s.stack
  /-- The current branch runs. -/
  run : E.closed = 18446744073709551615#64
  /-- The reference agrees. -/
  live : s.conditions.all id = true
  /-- The code after the last separator is the same. -/
  separator : E.separator = separatorByte s
  /-- The separator is in the script. -/
  within : E.separator ≤ E.code.length
  /-- The payload is short. -/
  short : data.length ≤ 520
  /-- The stack passed the last size check. -/
  few : rows.length ≤ 1000
  /-- The opcode count passed its check. -/
  counted : s.opCount ≤ 201
  /-- The registers that hold for the whole loop. -/
  site : EvalSite E (target op) u
  /-- X11 holds the opcode. -/
  code : u.regs 11 = word op.toNat
  /-- So does X12. -/
  copy : u.regs 12 = word op.toNat
  /-- X8 holds the result of the token reader, which is one. -/
  one : u.regs 8 = 1
  /-- The opcode is also in the frame. -/
  opcode : readLE u.mem (E.sp + 204#64) 4 = word op.toNat

/-- What follows a handler that has changed the main stack and the opcode
count as the reference says, or has failed with the same error. -/
def StackHandled (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) : Except ScriptError ExecState → Prop
  | .ok s => Checking p H lib post S base start E mine k s.opCount s.stack
  | .error e => Failing p H lib post S base start E mine k (Spend.statusCode e).toNat

/-- The handler of an opcode on the main stack has the result of the
reference and makes at most `cost` requests for storage. As in `OpcodeRuns`,
a number operand that is too long is excluded. -/
def StackRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : SpendContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {old : Word} {room : Nat} {data : List UInt8}
    {out : Word} {cap : Nat} {rows : List StackRow} {next : Nat} {s : ExecState} {u : State}
    {post : State → Prop},
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtStack H S base start E mine (k + cost) op old room data out cap rows s u →
    Script.Interpreter.execute c data next (Opcode.ofByte op) s ≠ .error .invalidNumber →
    StackHandled p H lib post S base start E mine k
      (Script.Interpreter.execute c data next (Opcode.ofByte op) s) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out z : Word} {E : EvalCall} {table tx cache : Word}
  {ctx : SpendContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {mine : List (Word × Nat)} {k j n room cap cost : Nat}
  {last : List UInt8} {rows : List StackRow} {s : ExecState} {L : Layout} {op : UInt8}
  {stack : List (List UInt8)}

/-- The facts about the call do not depend on its local variables. -/
theorem EvalFixed.during (h : EvalFixed p H lib S base start cell E) :
    EvalFixed p H lib S base start cell (E.during s L) :=
  have ⟨c, small⟩ := h
  ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8, c.9, c.10, c.11, c.12, c.13, c.14, c.15, c.16, c.17,
    c.18, c.19, c.20, c.21, c.22, c.23, c.24, c.25, c.26⟩, small⟩

/-- The facts about the checker do not depend on them either. -/
theorem EvalSpend.owning {flags : Script.Flags} {version : SigVersion}
    {blocks : List (Word × Nat)}
    (h : EvalSpend p H S base E table tx cache ctx flags version) :
    EvalSpend p H S base ((E.during s L).owning blocks) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg, h.ecdsa,
    h.versionArg⟩

/-- Nor on the position of the reader. -/
theorem EvalSpend.at_ {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H S base E table tx cache ctx flags version) (z : Word) :
    EvalSpend p H S base (E.at_ z) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg, h.ecdsa,
    h.versionArg⟩

/-- The version is one of the two for ECDSA. -/
theorem EvalSpend.versions {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H S base E table tx cache ctx flags version) :
    E.version = 0 ∨ E.version = 1 := by
  rcases h.ecdsa with eq | eq <;> rw [h.versionArg, eq] <;> decide

/-- The blocks of the alternative stack are apart from everything that an
opcode on the main stack may change. -/
theorem Between.altApart (fixed : EvalFixed p H lib S base start cell E)
    (h : Between H S base start E mine k m s L) :
    ∀ r ∈ ((E.during s L).owning L.blocks).ranges, ∀ b ∈ L.altBlocks, Apart r b := by
  have own (b : Word × Nat) (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have gap (b : Word × Nat) (mem : b ∈ L.altBlocks) {r : Word × Nat} (part : Part r S) :
      Apart r b := ((h.stage.work.away b (own b mem)).mono_right part).symm
  intro r mem b mem'
  change r ∈ E.range :: (E.vec, 24) :: (E.err, 4) :: L.blocks at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · exact gap b mem' fixed.frame.inside
  · exact gap b mem' fixed.inside
  · exact gap b mem' fixed.errInside
  · exact (List.pairwise_append.mp h.stage.work.apart).2.2 r mem b (List.mem_append_left _ mem')

/-- After changes to the main stack the whole state is again in place. The
script reader may have moved to `z`. -/
theorem Between.resume (fixed : EvalFixed p H lib S base start cell E)
    (h : Between H S base start E mine (k + j) m s L) (items : stackItems rows = stack)
    (later : Stage H S base m (((E.at_ z).during s L).owning L.blocks) (L.altBlocks ++ mine) k heap
      n old room last out cap rows []) :
    Between H S base start (E.at_ z) mine k heap { s with stack := stack, opCount := n }
      (L.main old room last out cap rows) := by
  obtain ⟨news, trail, own⟩ := h.trail
  obtain ⟨more, changes, listed⟩ := later.trail
  have ownL : ∀ b ∈ L.blocks, b ∈ news := fun b mem => own b (List.mem_append_left _ mem)
  have joined : HeapTrail H E.ranges start heap (more ++ news) :=
    EvalCall.resume (E := E.during s L) trail ownL changes
  have gap := h.altApart fixed
  have cell (o : Word) (i : Nat) (w : Word)
      (mem : (o, i, w) ∈ (((E.at_ z).during s L).owning L.blocks).cells) :
      readLE heap (E.sp + o) i = w := later.cells _ mem
  have alt : StackVector heap (E.sp + 336#64) L.altOut L.altCap L.altRows := by
    refine ⟨cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_]), ?_,
      ?_, h.alt.fits, h.alt.small, h.alt.null,
      h.alt.kept changes.keeps (fun b mem => Heap.block_owned (h.stage.work.live b
        (List.mem_append_right _ (List.mem_append_left _ mem))))
        (fun r mem => h.alt.apartFront (gap r mem))
        fun r mem b mem' => gap r mem b (List.mem_append_right _ mem')⟩
    · rw [BitVec.add_assoc]
      exact cell 344#64 8 _ (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_])
    · rw [BitVec.add_assoc]
      exact cell 352#64 8 _ (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_])
  exact ⟨Stage.resume trail ownL later, alt, h.altEven, h.altShort, ⟨more ++ news, joined,
    fun b mem =>
    (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (listed b mem))
      fun mem => List.mem_append_right _ (own b (List.mem_append_right _ mem))⟩, items, h.altItems,
    h.within⟩

/-- A proof about the main stack is enough for the loop. -/
theorem StackRuns.opcode (plain : ¬Special (Opcode.ofByte op)) (runs : StackRuns cost op) :
    OpcodeRuns cost op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ numbers done
  have old : c.sigVersion.isPreTapscript = true := by
    rcases around.spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  have live : s.conditions.all id = true := by
    refine at_.reached.resolve_right fun cond => plain ?_
    generalize Opcode.ofByte op = o at cond
    cases o <;> trivial
  have between := at_.between
  have items := between.items
  have payload := at_.payload
  subst payload
  have few := at_.few
  rw [← items, stackItems_length] at few
  have handled : Spend.handle c op L.last next s =
      Script.Interpreter.execute c L.last next (Opcode.ofByte op) s := by
    rw [Spend.handle, ite_eq_left live]
  have fixed := around.fixed
  refine runs (E := (E.during s L).owning L.blocks) (start := u.mem) (mine := L.altBlocks ++ mine)
    (next := next) (s := s)
    ⟨around.services, between.stage.fixed fixed.during, around.spend.owning, around.code,
      around.checker⟩
    ⟨between.stage.restart, items, EvalCall.during_closed (E := E) (L := L) live, live, rfl,
      between.within, at_.short, by omega, at_.counted, ⟨at_.site.1, at_.site.2⟩, at_.code,
      at_.copy, at_.one, at_.opcode⟩ (handled ▸ numbers) ?_
  rw [handled] at done
  cases result : Script.Interpreter.execute c L.last next (Opcode.ofByte op) s with
  | ok s' =>
    rw [result] at done handled
    have same : s' = { s with stack := s'.stack, opCount := s'.opCount } :=
      Spend.handle_plain old plain live handled
    intro v old' room' last' out' cap' rows' site r25 r26 r20 r12 items' stage
    have hold : EvalHold (E.during { s with stack := s'.stack, opCount := s'.opCount }
      (L.main old' room' last' out' cap' rows')) v.regs := site.hold
    rw [← same] at hold
    refine done v (L.main old' room' last' out' cap' rows') ⟨site.pc, hold⟩ r25 r26 r20 r12 ?_
    have whole := between.resume (z := E.cursor) fixed items' stage
    rwa [← same] at whole
  | error e =>
    rw [result] at done
    intro v r n' old' room' last' out' cap' rows' hold failed status stage
    exact done v r { s with stack := stackItems rows', opCount := n' }
      (L.main old' room' last' out' cap' rows') hold (FailedAt.exit failed) status
      (between.resume (z := E.cursor) fixed rfl stage)

end BtcLean.Impl.ISA.RV64.CoreEval
