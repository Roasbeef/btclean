import BtcLean.Impl.ISA.X86.PayToHashAdopt
import BtcLean.Impl.ISA.X86.PayToHashHashRun
import BtcLean.Impl.ISA.X86.PayToHashVerifyRun
import BtcLean.Impl.ISA.X86.ServedSegment

/-!
  # The hash and comparison opcodes in the loop of btcd's engine on x86-64

  Checked claims:
  * From the call of Step at HASH160 every run reaches the state after this
    opcode, with the hash of the top item in its place.
  * The same holds for EQUAL with the answer as the new top item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Cursor Since Passed Ready loopArea Entered opcodeArea
  opcodeWrites DirectCall hash160Call equalCall equalVerifyCall)
open BtcLean.Impl.ISA.X86.NewEngine (child)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items Pushed written)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {dest link : Word} {d fee i n : Nat}
  {I : Word → Prop} {m : Memory} {k : Site} {c : Cursor} {s t v : State} {top one two : List UInt8}
  {xs : List (List UInt8)} {before : Memory}

/-- The stack header for a routine. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Entered.items
    (h : Entered p H I k c dest link before v) (room : n < 1003) :
    Items p H ⟨v.regs 4, k.depth - 200, 48⟩ I v.mem k.vm k.main n 1003 := by
  rw [h.step.entry.2.1]
  have engine := (h.world.object h.world.engine).enter h.world.opcode (d := k.depth - 200)
    (top := 48) le_rfl (show 48 ≤ 512 by decide)
  have table := (h.world.object h.world.items).enter h.world.opcode (d := k.depth - 200)
    (top := 48) le_rfl (show 48 ≤ 512 by decide)
  obtain ⟨one, two, three⟩ := h.step.header
  exact
    { table := ⟨.owned (part_owned engine 288 8 (by decide)), by simpa using one⟩
      count := part_owned engine 296 8 (by decide)
      limit := ⟨.owned (part_owned engine 304 8 (by decide)),
        by simpa [BitVec.add_assoc] using three⟩
      room := room
      small := by decide
      slot := part_owned table (24 * n) 24 (by omega)
      apart := (h.world.apart.field 296 8 (by decide)).flip.field (24 * n) 24 (by omega) }

/-- The length of the stack. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Entered.count
    (h : Entered p H I k c dest link before v) (size : c.items = n) :
    readLE v.mem (k.vm + 296) 8 = word n := by
  have two := h.step.header.2.1
  rw [size] at two
  simpa [BitVec.add_assoc] using two

/-- An item as an operand of the routine. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Entered.item
    (h : Entered p H I k c dest link before v) (held : Held p I k.main v.mem i top)
    (few : i < 1003) :
    ∃ ptr room, ItemAt p H ⟨v.regs 4, k.depth - 200, 48⟩ k.vm v.mem
      (k.main + word (24 * i)) ptr room top := by
  rw [h.step.entry.2.1]
  have engine := (h.world.object h.world.engine).enter h.world.opcode (d := k.depth - 200)
    (top := 48) le_rfl (show 48 ≤ 512 by decide)
  have table := (h.world.object h.world.items).enter h.world.opcode (d := k.depth - 200)
    (top := 48) le_rfl (show 48 ≤ 512 by decide)
  obtain ⟨ptr, room, item, -⟩ := held.item (h.world.opcode.enter (d := k.depth - 200) (top := 48)
    le_rfl (show 48 ≤ 512 by decide)) engine table h.world.apart few
  exact ⟨ptr, room, item⟩

/-- The items at the entry of the routine. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Entered.on
    (h : Entered p H I k c dest link before v) (on : On p I k c xs before) :
    Stack p I k.main xs v.mem :=
  on.2.after (fun _ mem => mem) h.since.frame.same fun off n fits =>
    h.since.slots off n (by rw [on.1]; exact fits)

/-- A pushed answer is a new item. -/
theorem Added.bool {bit : Bool} {slot : Word} {heap : Memory} (h : Pushed p H bit slot m heap) :
    Added p H (Bool.item bit) slot m heap := by
  cases bit with
  | false =>
    exact ⟨0, h, ⟨⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      ⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | true => exact h

/-- After the nil return of a routine that left one new item above `xs`, the
loop has the state after the opcode. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Entered.went {cost : Nat} {byte : UInt8}
    (h : Entered p H I k c dest link before v) (call : DirectCall byte dest link)
    (stack : Stack p I k.main xs v.mem) (few : xs.length < 1000) (low : xs.length ≤ c.items)
    (small : top.length < 2 ^ 63)
    (back : Back v t) (segment : t.fsBase = v.fsBase) (nil : t.regs 0 = 0)
    (size : readLE t.mem (k.vm + 296) 8 = word (xs.length + 1))
    (added : Added p H top (k.main + word (24 * xs.length)) v.mem t.mem)
    (effect : GoEffect p writerAssert H (v.regs 4)
      (written k.vm k.main xs.length ++ [(v.regs 4 + 8, 40)]) cost v.mem t.mem) :
    CheckedArrives p t (Went p H I k
      { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 } (xs ++ [top]) cost
      before) := by
  rw [h.step.entry.2.1] at effect
  refine arrives_mono (h.done call (by omega) low effect back segment nil size)
    fun u ⟨same, passed, since⟩ => ?_
  obtain ⟨o, header, new, stored⟩ := added
  obtain ⟨-, inputs, slots⟩ := h.world.survives (d := xs.length) (by omega) effect
  rw [← same] at header new stored inputs slots
  exact .new passed since.trail (stack.after (fun _ mem => mem) inputs slots) rfl header
    (by simp only [word, BitVec.toNat_ofNat]; omega) new stored h.world

/-- The loop runs HASH160 on the top item. -/
theorem hash_step (h : Ready p H I k c t) (on : On p I k c (xs ++ [top]) t.mem)
    (calls : Calls p lib H d fee) (steady : Steady lib) (image : Image p I t.mem)
    (deep : 448 + d ≤ k.depth) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 1000) (op : c.bytes[c.pos]'h.step.remaining.1 = 169)
    (heap : H.charge 20 + fee ≤ H.room t.mem) :
    Served p lib (Went p H I k
      { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
      (xs ++ [Hash160.hash160 top]) (H.charge 20 + fee) t.mem) t := by
  have size : c.items = xs.length + 1 := by simpa using on.1
  refine .block (h.handle hash160Call bound charge (by omega) op).2 fun v at_ => ?_
  have stack := at_.on on
  have now : Image p I v.mem := image.along at_.since.frame fun _ mem => mem
  have enter := at_.enter (n := k.depth - 200) (slots := 48)
    (now.code (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160) (by simp [texts])) (by decide)
    (by omega) (by decide)
  obtain ⟨-, sp, -, -, -, -, r6⟩ := at_.step.entry
  obtain ⟨ptr, room, item⟩ := at_.item stack.top (by omega)
  have grown := at_.since.grown
  refine ((hash160_run enter calls now (by omega) r6
    (by simpa using at_.world.engine.read.field 0 1 (by decide))
    (at_.items (by omega)) (at_.count size) item ?_).fsBase steady).bind
    fun u ⟨⟨ret, r0, r3, count, added, effect⟩, seg⟩ => ?_
  · have := grown.room
    omega
  change Served p lib _ u
  exact .block (at_.went hash160Call stack.left (by omega) (by omega)
    (by rw [Hash160.hash160_length]; decide) ret seg r0 count
    added effect) fun _ done => .done done

/-- The loop runs EQUAL on the two top items. -/
theorem equal_step (h : Ready p H I k c t) (on : On p I k c (xs ++ [one, two]) t.mem)
    (calls : Calls p lib H d fee) (steady : Steady lib) (image : Image p I t.mem)
    (deep : 456 + d ≤ k.depth) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]'h.step.remaining.1 = 135)
    (heap : H.charge 1 ≤ H.room t.mem) :
    Served p lib (Went p H I k
      { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
      (xs ++ [Bool.item (two == one)]) (H.charge 1) t.mem) t := by
  have size : c.items = xs.length + 2 := by simpa using on.1
  refine .block (h.handle equalCall bound charge (by omega) op).2 fun v at_ => ?_
  have stack := at_.on on
  have now : Image p I v.mem := image.along at_.since.frame fun _ mem => mem
  have enter := at_.enter (n := k.depth - 200) (slots := 48)
    (now.code (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual) (by simp [texts])) (by decide)
    (by omega) (by decide)
  obtain ⟨-, sp, -, -, -, -, r6⟩ := at_.step.entry
  have upper : Held p I k.main v.mem (xs.length + 1) two := by
    simpa using stack (xs.length + 1) (by simp)
  have lower : Held p I k.main v.mem xs.length one := by simpa using stack xs.length (by simp)
  obtain ⟨ptr, room, item⟩ := at_.item upper (by omega)
  obtain ⟨src, cap, below⟩ := at_.item lower (by omega)
  have grown := at_.since.grown
  refine ((equal_run enter calls now (by omega) r6
    (by simpa using at_.world.engine.read.field 0 1 (by decide)) (at_.items (by omega)) (by omega)
    (at_.count size) item below ?_).fsBase steady).bind
    fun u ⟨⟨ret, r0, r3, count, added, effect⟩, seg⟩ => ?_
  · have := grown.room
    omega
  change Served p lib _ u
  exact .block (at_.went equalCall stack.left (by omega) (by omega)
    (by unfold Bool.item; split <;> decide) ret seg r0 count (.bool added) effect)
    fun _ done => .done done

/-- Execute returned to its caller, with nil if the spend passed and with a
script error otherwise. -/
def Final (k : Site) (bit : Bool) (t : State) : Prop :=
  t.pc = k.ra ∧ t.regs 4 = child k.old + 440 ∧
    t.regs 0 = if bit then 0 else btcdAMD64ErrorITabBase

/-- The loop runs EQUALVERIFY on the two top items. It goes on if they are
equal, and Execute returns an error otherwise. -/
theorem verify_step (h : Ready p H I k c t) (on : On p I k c (xs ++ [one, two]) t.mem)
    (calls : Calls p lib H d fee) (steady : Steady lib) (image : Image p I t.mem)
    (deep : 512 + d ≤ k.depth) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]'h.step.remaining.1 = 136)
    (canonical : k.ra.toNat < 2 ^ 47) (heap : H.charge 1 + errorCost H 21 ≤ H.room t.mem) :
    Served p lib (fun u => if two == one then Went p H I k
      { c with pos := c.pos + 1, items := xs.length, count := c.count + 1 } xs
        (H.charge 1 + errorCost H 21) t.mem u else Final k false u) t := by
  have size : c.items = xs.length + 2 := by simpa using on.1
  refine .block (h.handle equalVerifyCall bound charge (by omega) op).2 fun v at_ => ?_
  have stack := at_.on on
  have now : Image p I v.mem := image.along at_.since.frame fun _ mem => mem
  have enter := at_.enter (n := k.depth - 200) (slots := 48)
    (now.code (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify) (by simp [texts]))
    (by decide) (by omega) (by decide)
  obtain ⟨-, sp, -, -, -, -, r6⟩ := at_.step.entry
  have upper : Held p I k.main v.mem (xs.length + 1) two := by
    simpa using stack (xs.length + 1) (by simp)
  have lower : Held p I k.main v.mem xs.length one := by simpa using stack xs.length (by simp)
  obtain ⟨ptr, room, item⟩ := at_.item upper (by omega)
  obtain ⟨src, cap, below⟩ := at_.item lower (by omega)
  have grown := at_.since.grown
  have code : v.regs 0 = Tokenizer.record btcdAMD64OpcodesBase 136 := by
    have := at_.step.record
    rwa [List.getD_eq_getElem _ _ h.step.remaining.1, op] at this
  refine ((equalVerify_run enter calls now (by omega) code r6
    (by simpa using at_.world.engine.read.field 0 1 (by decide)) (at_.items (by omega)) (by omega)
    ((at_.world.apart.field 288 24 (by decide)).flip.field (24 * xs.length) 24 (by omega))
    (at_.count size) item below ?_).fsBase steady).bind
    fun u ⟨⟨ret, checked, count, effect⟩, seg⟩ => ?_
  · have := grown.room
    omega
  change Served p lib _ u
  rw [sp] at effect
  cases same : two == one with
  | true =>
    rw [same] at checked
    refine .block (at_.done equalVerifyCall (by omega) (by omega) effect ret seg checked.1 count)
      fun w ⟨mem, passed, since⟩ => .done ?_
    obtain ⟨-, inputs, slots⟩ := at_.world.survives (d := xs.length) (by omega) effect
    rw [← mem] at inputs slots
    exact ⟨I, passed, ⟨rfl, stack.left.after (fun _ mem => mem) inputs slots⟩, since.trail⟩
  | false =>
    rw [same] at checked
    exact .block (at_.failed equalVerifyCall (by omega) effect ret seg checked canonical)
      fun w ⟨pc, top, _, _, _, tag, _⟩ => .done ⟨pc, top, tag⟩


end BtcLean.Impl.ISA.X86.PayToHash
