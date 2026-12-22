import RattleMemory
import RattleMemoryRun

/-!
  # Reading one byte from an arbitrary user address

  btcd tests the DER sequence tag with a byte comparison. A single
  byte lies within its own cache line and page even at the last
  address of either. We need permission for that byte alone.

  Checked claims:
  * Byte addressing agrees for the common base and scaled-index forms.
  * One translation and one load yield the addressed byte at every placement.
  * Physical contents supply the required answer without any write.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {r : Regs} {s : State} {a d : Word} {permit : Word → Prop} {seg : Seg}
  {b : Gpr} {ix : Option Index}

private theorem user_byte (span : UserSpan permit a 1) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 (by decide)).1

private theorem linear_byte (e : Sem.Env) (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (span : UserSpan permit a 1) : Sem.linearAddress seg a 1 .read e r = .ret (a, r) := by
  have start : Segmentation.start r seg a = a := by
    rw [Segmentation.start, Regs.addressWidth, Regs.in64BitMode, flat.1]
    rcases ds with rfl | rfl <;> change (0 : Word) + a = a <;> simp
  have range : Segmentation.canonicalRange r a 1 = true := by
    have canon := canonical_user r a (user_byte span)
    change (Segmentation.canonical r a && Segmentation.canonical r (a + 0)) = true
    simp [canon]
  have good : Segmentation.linear r seg a 1 .read = .ret a := by
    rw [Segmentation.linear, flat.1]
    change Segmentation.flat r seg a 1 .read = _
    simp only [Segmentation.flat, flat.2.2.1, Bool.not_false, Bool.or_true, ↓reduceIte, start,
      Segmentation.checked, range]
  have lass : Sem.checkLass seg a 1 .read e r = .ret ((), r) := by
    change Sem.raiseIf (Segmentation.lassViolation r _ a 1) _ e r = _
    rw [Segmentation.lassViolation, flat.2.2.2]
    rfl
  unfold Sem.linearAddress
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), good]
  rcases ds with rfl | rfl <;> exact bind_ret (fun _ => pure a) lass

private theorem locate_byte (e : Sem.Env) (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (span : UserSpan permit a 1) :
    Translates (Sem.locate seg a 1 .read e r) .read a 1
      (fun p => .ret (List.range' p 1, r)) := by
  have det : Sem.detach (Sem.linearAddress seg a 1 .read) e r = .ret (.ret a, r) := by
    rw [Sem.detach, linear_byte e flat ds span]
    rfl
  have attempt : Sem.attempt (Sem.linearAddress seg a 1 .read) e r = .ret (.inr a, r) := by
    unfold Sem.attempt
    rw [bind_ret _ det]
    rfl
  have check : Sem.checkAlignment a 1 e r = .ret ((), r) := by
    unfold Sem.checkAlignment
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), Nat.mod_one]
    simp [Sem.when]
    rfl
  have aligned : Sem.linearAligned seg a 1 .read e r = .ret (a, r) := by
    unfold Sem.linearAligned
    rw [bind_ret _ attempt]
    exact bind_ret (fun _ => pure a) check
  have access : Sem.programAccess .read e r = .ret (⟨.read, .user, .b64⟩, r) := by
    unfold Sem.programAccess
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), flat.2.1,
      Regs.addressWidth, Regs.in64BitMode, flat.1]
    rfl
  have page : 1 ≤ pageBytes - a.toNat % pageBytes := by unfold pageBytes; omega
  have line : (1 ≤ᵇ lineBytes - a.toNat % lineBytes) = true := by
    rw [leb_iff]
    unfold lineBytes
    omega
  have translate : Translates (Physical.locate a 1 ⟨.read, .user, .b64⟩) .read a 1
      (fun p => .ret (List.range' p 1)) := by
    simp only [Physical.locate, min_eq_left page, beq_self_eq_true, ↓reduceIte,
      Physical.locateLines, line]
    exact ⟨_, rfl, fun _ _ => rfl⟩
  unfold Sem.locate
  rw [bind_ret _ aligned]
  unfold Sem.locatePages
  rw [bind_ret _ access]
  exact translate.bind (fun loc => .ret (loc, r))

private theorem one_byte (cpu : CpuModel) (p : PAddr) :
    Physical.load cpu .ordinary 8 (List.range' p 1) =
      .ask (.load (List.range' p 1)) (fun value => .ret (Bits.zext 8 value)) := by
  have one : Physical.within 8 p 1 = true := by
    rw [Physical.within, leb_iff]
    omega
  have split : Physical.split cpu .ordinary false ⟨0, List.range' p 1⟩ =
      .ret [⟨0, List.range' p 1⟩] := by
    rw [Physical.split, show (List.range' p 1).headD 0 = p from rfl, List.length_range',
      Physical.tears, Physical.tearing, one]
    rfl
  rw [Physical.load, split]
  change Prog.ask (.load (List.range' p 1))
    (fun x => .ret ((0 : Byte) ||| (Bits.zext 8 x <<< (0 : Nat)))) = _
  simp

/-- A byte operand computed from low registers loads exactly the
addressed virtual byte at every physical placement. -/
theorem read_byte_operand (e : Sem.Env) (same : SameGprs s r) (low : LowAddress b ix)
    (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (span : UserSpan permit (memOffset s b ix d) 1) :
    let a := memOffset s b ix d
    ReadsAt (readMem .b8 (memAddress seg b ix d) e r) s.mem a 1 (.ret (s.mem a, r)) := by
  let a := memOffset s b ix d
  have tr : Translates (locateMem (memAddress seg b ix d) 1 .read e r)
      .read a 1 (fun p => .ret (List.range' p 1, r)) := by
    unfold locateMem
    rw [bind_ret _ (effective_eq e seg d same low)]
    exact locate_byte e flat ds span
  obtain ⟨k, event, ok⟩ := tr.bind (fun x => Sem.load 8 x.1 e x.2)
  refine ⟨k, event, ?_⟩
  intro p hp
  rw [ok p hp]
  change ∃ f, (Physical.load e.cpu .ordinary 8 (List.range' p 1)).bind
    (fun v => .ret (v, r)) = Prog.ask (.load (List.range' p 1)) f ∧ _
  rw [one_byte]
  refine ⟨fun v => .ret (Bits.zext 8 v, r), rfl, ?_⟩
  change Prog.ret (Bits.zext 8 (Bits.zext 8 (readLE s.mem a 1)), r) = Prog.ret (s.mem a, r)
  simp [readByte, Bits.zext, BitVec.zeroExtend]

/-- A single physical byte from the backed array supplies the reply,
including at the final address of a page or cache line. -/
theorem ReadsAt.byte_ram {α : Type} {m : Memory} {tree next : Prog α}
    {bias : Nat} {ram : Contents} {post : Contents → α → Prop}
    (read : ReadsAt tree m a 1 next) (span : UserSpan permit a 1)
    (mem : Backs bias ram m) (tail : RamRun bias post ram next) :
    RamRun bias post ram tree := by
  obtain ⟨k, rfl, hk⟩ := read
  refine .translate (user_byte span) ?_
  obtain ⟨f, load, finish⟩ := hk _ (Nat.mod_one _)
  rw [load]
  apply RamRun.load
  rw [(mem.bytes span).reply (by decide), finish]
  exact tail

#assert_axioms read_byte_operand
#assert_axioms ReadsAt.byte_ram

end BtcLean.Impl.ISA.X86.Rattle
