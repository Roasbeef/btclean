import BtcLean.Impl.ISA.X86.ExecuteHashAllocate

/-!
  # Popping the top slice in x86-64 opcodeHash160

  Checked claims:
  * The linked nipN call returns to +42 with the original header
    words and a nil error and leaves the depth one smaller.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

/-- Saving the handler frame and the link to nipN preserves all
reads outside the 448-byte scratch area. -/
theorem hashStores_framed (m : Memory) (sp bp vm : Word) :
    Framed m (hashStores m sp bp vm) sp 448 := by
  unfold hashStores
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The linked call and checked RET return the original slice
pointer, length and capacity to opcodeHash160 with a nil error. -/
def HashPopped (p : Permissions) (sp vm ptr len cap : Word) (d : Nat) (s t : State) : Prop :=
  (∃ call before, CheckedTrace p s call ∧ call.pc = btcdAMD64NipNBase ∧
    CheckedTrace p call before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t) ∧
  t.pc = btcdAMD64OpcodeHash160Base + 42 ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = sp + 392 ∧
  t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
  t.mem = nippedWith (hashStores s.mem sp (s.regs 5) vm) sp vm (sp + 392) d ∧
  t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧ t.regs 7 = 0 ∧ t.regs 6 = 0

/-- The hash helper and its nested pop form a continuous checked trace. -/
theorem HashPopped.trace {s t : State} (h : HashPopped p sp vm ptr len cap d s t) :
    CheckedTrace p s t := by
  obtain ⟨_, _, run, _, path, _, ret⟩ := h.1
  exact run.trans (path.tail ret)

/-- The handler's actual nipN call checks the top header, decrements
the depth and returns the three header words to the hash caller. -/
theorem hashPop {s : State}
    (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (nip : Mapped btcdAMD64NipNBase btcdAMD64NipN s.mem)
    (code : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 448) (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440) (update : UserSpan p.writable vm 440)
    (array : UserSpan p.readable (StackPush.slot main d) 24)
    (apart : DisjointRead sp 448 vm 440) (item : DisjointRead sp 448 (StackPush.slot main d) 24)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (outside : DisjointRead sp 448 (s.regs 14 + 16) 8)
    (large : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 400).toNat)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 280).toNat)
    (addr : s.pc = btcdAMD64OpcodeHash160Base) (top : s.regs 4 = sp + 400) (recv : s.regs 6 = vm)
    (head : SliceAt s.mem (vm + 288) main (word (d + 1)) 1003) (bound : d < 1000)
    (slice : SliceAt s.mem (StackPush.slot main d) ptr len cap) :
    ∃ t, HashPopped p sp vm ptr len cap d s t := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  dsimp only at addr top recv mapped nip guard outside large room head slice
  subst pc
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, path, dest, stack, bp, g, seg, lo, hi, src, idx, mem⟩ :=
    hashNip (f := f) (fs := fs) mapped ex (missesText write ex) write read guard large top recv
  dsimp only at dest stack bp g seg lo hi src idx mem
  subst pc heap tls
  have image := Eval.preserve path nip code
  have sub : UserSpan p.writable sp 440 := by simpa using write.field 0 440 (by decide)
  have safe := missesText sub code
  have engine : DisjointRead sp 440 vm 440 := by simpa using apart.storeField 0 440 (by decide)
  have slot : DisjointRead sp 440 (StackPush.slot main d) 24 := by
    simpa using item.storeField 0 440 (by decide)
  have kept := hashStores_framed m sp (r 5) vm
  have size : readLE m (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using head.2.1
  have start := nipEntryWith (f := fl) (fs := fs) (d := d) image code safe sub read engine
    stack bp (by rw [g]; exact guard) (by rw [g, kept _ _ outside]; exact room)
    src idx ((kept _ _ (apart.field 296 8 (by decide))).trans size) bound
  have same {x : Word} (gap : DisjointRead sp 448 x 24) {a b c : Word}
      (h : SliceAt m x a b c) : SliceAt (hashStores m sp (r 5) vm) x a b c :=
    ⟨(kept _ _ (gap.field 0 8 (by decide))).trans h.1,
      (kept _ _ (gap.field 8 8 (by decide))).trans h.2.1,
      (kept _ _ (gap.field 16 8 (by decide))).trans h.2.2⟩
  have link : readLE (hashStores m sp (r 5) vm) (sp + 288) 8 = btcdAMD64OpcodeHash160Base + 42 :=
    BtcLean.Impl.Btcd.RiscV.readLE_store64 _ _ _
  obtain ⟨before, t, body, decode, ret, addr, rsp, base, thread, tls, l, h, out, args⟩ :=
    nipWith image code safe (missesText update code) read update array engine slot.flip
      (same (apart.field 288 24 (by decide)) head) (same item slice) link start
      (fun mapped top saved back => leaveNipWith mapped code frame top saved back (by decide))
  exact ⟨t, ⟨_, before, path, rfl, body, decode, ret⟩, addr, rsp, base,
    thread.trans g, tls, l.trans lo, h.trans hi, out, args⟩

end BtcLean.Impl.ISA.X86.Execute
