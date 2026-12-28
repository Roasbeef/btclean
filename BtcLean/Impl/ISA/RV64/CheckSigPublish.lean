import BtcLean.Impl.ISA.RV64.ExecutePushStore
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackPush

/-!
  # The two pushes of btcd's RV64 opcodeCheckSig

  The opcode pushes one byte for the answer true. In a tapscript an empty
  signature takes a second path, which pushes an empty item. Both paths store
  the slice in the free row of the main stack.

  Checked claims:
  * Each path stores the new depth and the slice, and nothing else.
  * The second path then returns the nil error.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra vm main : Word} {d slots : Nat}

set_option hygiene false in
/-- Start a block at the given offset of opcodeCheckSig. The numbers are the
start and the length of the region that the block decodes. -/
macro (name := checkSigPiece) "check_sig_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64OpcodeCheckSig $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- The address of a row as the code computes it. -/
private theorem place (main : Word) (d : Nat) :
    24 * word (d + 1) + (-24 + main) = StackPush.slot main d := by
  rw [← Execute.slotAddress main d, BitVec.add_assoc]
  rfl

/-- An address in a row as the code computes it. -/
private theorem shift (main : Word) (d : Nat) (c : Word) :
    24 * word (d + 1) + (-24 + (main + c)) = StackPush.slot main d + c := by
  rw [← place]
  simp only [BitVec.add_assoc]

/-- The opcode appends the slice in its registers to the main stack. -/
theorem appendTrue (image : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (run : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (self : r 16 = vm) (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (header : NewEngine.SliceAt m (vm + 288) main (word d) (word slots))
    (space : d + 1 ≤ slots) (small : slots < 2 ^ 32)
    (update : DataAccess p.writable (vm + 296) 8)
    (write : Span p.writable (StackPush.slot main d) 24)
    (align : (StackPush.slot main d).toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (engineFlag : DisjointRead (vm + 296) 8 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2196, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2338 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = StackPush.write m vm main d (r 10) (r 5) (r 5)) := by
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a288 : DataAccess p.readable (vm + 288) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a304 : DataAccess p.readable (vm + 304) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have first : readLE m (vm + 288) 8 = main := by simpa using header.1
  have long : readLE m (vm + 296) 8 = word d := by
    rw [show vm + 296 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]; exact header.2.1
  have room : readLE m (vm + 304) 8 = word slots := by
    rw [show vm + 304 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]; exact header.2.2
  have succ : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  check_sig_piece 2196 142
  frame_run mapped ex engine engine lined [self, a296, a288, a304, first, long, room, succ]
  have count (n : Nat) (h : n ≤ slots) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by rw [count _ space, count _ le_rfl]; simpa using space)]
  rv_block mapped
  simp only [self, BitVec.reduceAdd]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place main d, shift main d, store64]
  row_store write align
  row_store write align
  have addr : site + (110#64 + (8241152 + -1650)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
      (StackPush.slot main d + 8) (r 5)) (StackPush.slot main d + 16) (r 5))
      btcdRV64Barrier 4 = 0 :=
    ((slotFlag.storeField 16 8 (by decide)).read_store _ _).trans
      (((slotFlag.storeField 8 8 (by decide)).read_store _ _).trans
        ((engineFlag.read_store _ _).trans off))
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped 142
  subst eq
  exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, rfl, rfl,
    by simp [StackPush.write, store64]⟩

/-- For an empty signature in a tapscript the opcode appends an empty slice. Its
pointer is an address in the image. -/
theorem appendEmpty (image : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (run : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (self : r 16 = vm) (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (header : NewEngine.SliceAt m (vm + 288) main (word d) (word slots))
    (space : d + 1 ≤ slots) (small : slots < 2 ^ 32)
    (update : DataAccess p.writable (vm + 296) 8)
    (write : Span p.writable (StackPush.slot main d) 24)
    (align : (StackPush.slot main d).toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (engineFlag : DisjointRead (vm + 296) 8 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 684, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 820 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        ∃ ptr, t.mem = StackPush.write m vm main d ptr 0 0) := by
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a288 : DataAccess p.readable (vm + 288) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a304 : DataAccess p.readable (vm + 304) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have first : readLE m (vm + 288) 8 = main := by simpa using header.1
  have long : readLE m (vm + 296) 8 = word d := by
    rw [show vm + 296 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]; exact header.2.1
  have room : readLE m (vm + 304) 8 = word slots := by
    rw [show vm + 304 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]; exact header.2.2
  have succ : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  check_sig_piece 684 136
  frame_run mapped ex engine engine lined [self, a296, a288, a304, first, long, room, succ]
  have count (n : Nat) (h : n ≤ slots) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by rw [count _ space, count _ le_rfl]; simpa using space)]
  rv_block mapped
  simp only [self, BitVec.reduceAdd]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place main d, shift main d, store64]
  row_store write align
  row_store write align
  have addr : site + (100#64 + (8241152 + -128)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
      (StackPush.slot main d + 8) 0) (StackPush.slot main d + 16) 0)
      btcdRV64Barrier 4 = 0 :=
    ((slotFlag.storeField 16 8 (by decide)).read_store _ _).trans
      (((slotFlag.storeField 8 8 (by decide)).read_store _ _).trans
        ((engineFlag.read_store _ _).trans off))
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped 136
  subst eq
  exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, rfl, rfl,
    _, by simp [StackPush.write, store64]; rfl⟩

/-- After the push of an empty item the opcode returns the nil error. -/
theorem leaveEmpty (image : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (run : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigBase + 820, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 1056 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p =>
      TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.CheckSigLoop
