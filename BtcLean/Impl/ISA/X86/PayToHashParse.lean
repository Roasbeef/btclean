import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.ParseComplete
import BtcLean.Impl.ISA.X86.PayToHashPop

/-!
  # The parse of the redeem script on x86-64

  Checked claim: every run of checkScriptParses on a complete script of version
  zero returns nil. It writes only its own frame and argument slots.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {depth top : Nat} {I : Word → Prop}
  {start m : Memory} {s : State} {bytes : List UInt8} {g sp data : Word}

/-- The parser's frame, its two spills and all of its inputs are as the
machine proof of the parser needs them. -/
theorem parse_access (f : GoFrame p H ⟨sp + word 232, depth, top⟩ g I start m)
    (deep : 272 ≤ depth) (args : 24 ≤ top) (user : Canonical p) (tables : Opcodes p I start)
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (source : Source p H ⟨sp + word 232, depth, top⟩ m data bytes.length) :
    Parse.CompleteAccess p sp g data bytes := by
  have whole : sp + word 232 - word 232 = sp := BitVec.add_sub_cancel _ _
  have near : sp + word 232 - word 240 = sp - 8 := by simp only [word]; bv_omega
  have far : sp + word 232 - word 272 = sp - 40 := by simp only [word]; bv_omega
  have frame {b : Word} {n : Nat} (span : Span (StackArea.Off ⟨sp + word 232, depth, top⟩) b n) :
      DisjointRead sp 256 b n ∧ DisjointRead (sp - 8) 8 b n ∧ DisjointRead (sp - 40) 8 b n := by
    have one := f.held.apart_low (k := 232) (n := 256) span (by dsimp only; omega)
      (by dsimp only; omega)
    have two := f.held.apart_low (k := 240) (n := 8) span (by dsimp only; omega)
      (by dsimp only; omega)
    have three := f.held.apart_low (k := 272) (n := 8) span deep (by dsimp only; omega)
    dsimp only at one two three
    rw [whole] at one
    rw [near] at two
    rw [far] at three
    exact ⟨one, two, three⟩
  have input {b : Word} {n : Nat} (span : Span I b n) := frame (span.mono f.off)
  have slots {P : Word → Prop} (held : Span P (sp + word 232 - word depth) (depth + top)) :
      Span P sp 256 ∧ Span P (sp - 8) 8 ∧ Span P (sp - 40) 8 := by
    have one := f.held.low held (k := 232) (n := 256) (by dsimp only; omega) (by dsimp only; omega)
    have two := f.held.low held (k := 240) (n := 8) (by dsimp only; omega) (by dsimp only; omega)
    have three := f.held.low held (k := 272) (n := 8) deep (by dsimp only; omega)
    dsimp only at one two three
    rw [whole] at one
    rw [near] at two
    rw [far] at three
    exact ⟨one, two, three⟩
  have read := slots f.held.read
  have write := slots f.held.write
  have script := frame source.2.2
  have slot := input (tables.slot.mono fun _ h => h.2)
  have rows := input (tables.records.mono fun _ h => h.2)
  have hits := input (tables.hits.mono fun _ h => h.2)
  have flag := input (tables.barrier.mono fun _ h => h.2)
  have guard := input f.guard.2.2
  have code := input next.2.1
  exact {
    layout := {
      parser := parser.1
      separate := (input parser.2.1).1
      read := user.read read.1
      write := user.write write.1
      next := next.1
      away := code.2.1
      spill := user.write write.2.1
      reload := user.read read.2.1 }
    guard := user.read f.guard.2.1
    guardFrame := guard.1
    guardSpill := guard.2.1
    tables := ⟨script.1, slot.1, rows.1, hits.1⟩
    spill := ⟨script.2.1, slot.2.1, rows.2.1, hits.2.1⟩
    separate := code.1.storeField 112 88 (by decide)
    barrier := user.read (tables.barrier.mono fun _ h => h.1)
    flag := flag.1
    flagSpill := flag.2.1
    lookup := fun i lt => (tables.lookup user source.1 _).1
    recordRW := ⟨user.write write.2.2, user.read read.2.2⟩
    recordGuard := guard.2.2
    recordTables := ⟨script.2.2, slot.2.2, rows.2.2, hits.2.2⟩
    recordFlag := flag.2.2 }

/-- The parser changes its frame, its spills and two argument slots only. -/
theorem parse_effect {heap : Memory} (held : StackArea.Held p H ⟨sp, depth, 40⟩)
    (deep : 272 ≤ depth) (link : readLE heap sp 8 = readLE m sp 8)
    (kept : ∀ a n, DisjointRead (sp - word 232) 256 a n → DisjointRead (sp - word 232 - 8) 8 a n →
      DisjointRead (sp - word 232 - 40) 8 a n → readLE heap a n = readLE m a n) :
    GoEffect p writerAssert H sp [(sp + 8, 16)] 0 m heap := by
  have floor : H.floor + depth ≤ sp.toNat := held.deep
  have bound : sp.toNat + 40 ≤ 2 ^ 64 := (held.base held.write).1
  have byte {x : Word} (out : x.toNat + 272 < sp.toNat ∨ sp.toNat + 24 ≤ x.toNat) :
      heap x = m x := by
    have gap {k n : Nat} (deep : k ≤ 272) (fits : n ≤ k + 24) :
        DisjointRead (sp - word k) n x 1 := by
      intro j hj
      obtain rfl : j = 0 := by omega
      have lt := x.isLt
      rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _, BitVec.toNat_sub,
        StackArea.below_nat (by omega)]
      omega
    have near : sp - word 232 - 8 = sp - word 240 := by simp only [word]; bv_omega
    have far : sp - word 232 - 40 = sp - word 272 := by simp only [word]; bv_omega
    have eq := kept x 1 (gap (by decide) (by decide)) (near ▸ gap (by decide) (by decide))
      (far ▸ gap (by decide) (by decide))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  refine .plain (fun x mine => byte ?_) fun x safe out => ?_
  · have off : depth + 40 ≤ (x - (sp - word depth)).toNat := held.records x mine
    have lt := x.isLt
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at off
    omega
  have gap : 16 ≤ (x - (sp + 8)).toNat := out _ (List.mem_singleton_self _)
  by_cases near : sp.toNat ≤ x.toNat ∧ x.toNat < sp.toNat + 8
  · have eq : x = sp + word (x.toNat - sp.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [eq, ← BtcLean.Impl.ISA.readLE_byte heap sp (w := 8) le_rfl (by omega),
      ← BtcLean.Impl.ISA.readLE_byte m sp (w := 8) le_rfl (by omega), link]
  refine byte ?_
  have high : x.toNat < H.floor ∨ sp.toNat ≤ x.toNat := safe.high
  have eight : (sp + 8).toNat = sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change sp.toNat + 8 < _; omega)
  rw [BitVec.toNat_sub, eight] at gap
  omega

/-- Every run on a complete script returns nil. -/
theorem parse_run
    (enter : GoEnter p H depth 40 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses I
      start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 272 ≤ depth) (r0 : s.regs 0 = 0)
    (r1 : s.regs 1 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) bytes.length)
    (stored : Stored (s.regs 3) bytes s.mem) (valid : Spend.Parses bytes) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = 0 ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] 0 s.mem t.mem := by
  have held := enter.frame.held
  have down : s.regs 4 - word 232 + word 232 = s.regs 4 := BitVec.sub_add_cancel _ _
  have access := parse_access (sp := s.regs 4 - word 232) (by rw [down]; exact enter.frame) deep
    (by decide) user tables parser next (by rw [down]; exact source)
  have barrier := (tables.now enter.frame).2
  have live := (tables.now enter.frame).1
  have bound : (readLE start (s.regs 14 + 16) 8).toNat + depth ≤ (s.regs 4).toNat :=
    enter.frame.bound
  have guard : (readLE s.mem (s.regs 14 + 16) 8).toNat < (s.regs 4 - word 232).toNat := by
    rw [enter.frame.read enter.frame.guard.2.2, StackArea.below_nat (by omega)]
    omega
  have down' : s.regs 4 - word 232 + 232 = s.regs 4 := down
  have run := (Parse.returns_complete (f := s.flags) (fs := s.fsBase) access
    (parser.now enter.frame) (next.now enter.frame) down.symm r0 r1 enter.run.low enter.run.high
    (by rw [down']; exact enter.canonical) guard barrier stored live small room.1 room.2
    valid).arrives
  have same : (⟨btcdAMD64CheckScriptParsesBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [← enter.run.pc]
  rw [same, down'] at run
  refine arrives_mono run fun t ⟨⟨pc, stack, _, thread, _, low, high, t0, _⟩, link, kept⟩ => ?_
  refine ⟨⟨pc, stack.trans (by simp only [word]; bv_omega), thread, low, high⟩, t0,
    parse_effect held deep (by rw [down'] at link; exact link) kept⟩

end BtcLean.Impl.ISA.X86.PayToHash
