import BtcLean.Impl.ISA.X86.VerifyTemplates

/-!
  # Returning from both x86-64 template calls

  The calls share a return slot and use overlapping frames below it.
  Their callers use only the false return, register and frame facts.

  Checked claims:
  * The checked calls reach the predicates at the same load bias.
  * A negative match returns to the linked continuation with the
    interpreter result and saved status register still live.
  * The saved script, witness mask and other caller slots survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs err pk a : Word} {n : Nat}

/-- The loaded symbol is executable and outside the verifier frame. -/
def TemplateText (p : Permissions) (m : Memory) (sp base : Word)
    (code : Array (BitVec 8)) : Prop :=
  Mapped base code m ∧ UserSpan p.executable base code.size ∧
  DisjointRead sp 2632 base code.size

/-- The verifier and two template helpers operate on a short locking script. -/
structure TemplateEnv (p : Permissions) (m : Memory) (base sp fs pk : Word) : Prop where
  /-- The verifier contains the call sites. -/
  text : TemplateText p m sp base verdictCode
  /-- The relative P2SH target is loaded. -/
  p2sh : TemplateText p m sp (base + 0x265a0) coreAMD64IsPayToScriptHash
  /-- The relative witness target is loaded. -/
  witness : TemplateText p m sp (base + 0x26c60) coreAMD64IsWitnessProgram
  /-- All caller and helper slots are readable. -/
  read : UserSpan p.readable sp 2632
  /-- All caller and helper slots are writable. -/
  write : UserSpan p.writable sp 2632
  /-- The program vector is aligned for MOVAPS. -/
  aligned : sp.toNat % 16 = 0
  /-- Both canary loads are permitted. -/
  tls : UserSpan p.readable (fs + 40) 8
  /-- The canary lies outside both frames. -/
  key : DisjointRead sp 2632 (fs + 40) 8
  /-- The size field is readable. -/
  size : UserSpan p.readable (pk + 28) 4
  /-- Frame writes do not change the prevector. -/
  safe : DisjointRead sp 2632 pk 32
  /-- The locking script contains at most three bytes in either layout. -/
  short : ∃ data n, Core.Storage m pk data n ∧ n ≤ 3

/-- The mapped symbol survives a change confined to the verifier frame. -/
theorem TemplateText.after {code : Array (BitVec 8)} (h : TemplateText p m sp base code)
    (frame : Framed m heap sp 2632) : TemplateText p heap sp base code :=
  ⟨frame.mapped h.2.2 h.1, h.2⟩

/-- Writes inside the frame preserve all template inputs. -/
theorem TemplateEnv.after (env : TemplateEnv p m base sp fs pk)
    (frame : Framed m heap sp 2632) : TemplateEnv p heap base sp fs pk := by
  obtain ⟨data, len, layout, limit⟩ := env.short
  exact ⟨env.text.after frame, env.p2sh.after frame, env.witness.after frame,
    env.read, env.write, env.aligned, env.tls, env.key, env.size, env.safe,
    data, len, layout.after frame env.safe, limit⟩

/-- Helper frames, the return link and call arguments fit below the saved P2SH bit. -/
def TemplateFrame (m out : Memory) (sp : Word) : Prop :=
  Framed m out (sp + 1792#64) 104

/-- A change within the template space stays within the verifier frame. -/
theorem TemplateFrame.whole (frame : TemplateFrame m heap sp) : Framed m heap sp 2632 :=
  fun a n gap => frame a n (gap.storeField 1792 104 (by decide))

/-- Consecutive helper calls may reuse the same private space. -/
theorem TemplateFrame.trans (first : TemplateFrame m heap sp)
    (second : TemplateFrame heap out sp) : TemplateFrame m out sp :=
  fun a n gap => (second a n gap).trans (first a n gap)

/-- All higher slots retain their values across the template calls. -/
theorem TemplateFrame.slot (frame : TemplateFrame m heap sp) (off : Word) (j : Nat)
    (lo : 1896 ≤ off.toNat) (hi : off.toNat + j ≤ 2632) :
    readLE heap (sp + off) j = readLE m (sp + off) j := by
  apply frame
  apply DisjointRead.atOffsets
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem canonical {permit : Word → Prop} (h : UserSpan permit a n)
    (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (h.2 0 pos).1

private theorem preserved {off : Word} {width : Nat} (frame : Framed m heap (sp + off) width)
    (lo : 1792 ≤ off.toNat) (hi : off.toNat + width ≤ 1896) : TemplateFrame m heap sp := by
  intro a n gap
  have safe := gap.storeField (off.toNat - 1792) width (by omega)
  have addr : sp + 1792#64 + BitVec.ofNat 64 (off.toNat - 1792) = sp + off := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [addr] at safe
  exact frame _ _ safe

/-- If the linked P2SH predicate returns false after the call, the
verifier resumes at offset 1491 with the witness match still false. -/
theorem callP2SHWith (text : TemplateText p m sp base verdictCode)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (ex : UserSpan p.executable (base + 0x265a0) coreAMD64IsPayToScriptHash.size)
    (check : ∀ {mem} {rs : Nat → Word} {fl}, Framed m mem sp 2632 →
      rs 4 = sp + 1840#64 + 24 → (readLE mem (rs 4) 8).toNat < 2 ^ 47 → rs 7 = pk →
      Returns p ⟨base + 0x265a0, rs, fl, mem, fs⟩ (ShortReturn rs mem (sp + 1840#64) fs 24))
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (miss : readLE m (sp + 1880#64) 1 = 0) :
    CheckedArrives p ⟨base + 1465, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1491 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      t.regs 0 = 0 ∧ readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame m t.mem sp) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, top, bp, status, yes, script,
      link, same, frame⟩ :=
    invokeP2SH (f := f) (fs := fs) text.1 text.2.2 read write args ptr
      (canonical ex (by decide +kernel)) text.2.1
  dsimp only at dest thread top bp status yes script link same frame
  subst pc seg
  have localFrame : TemplateFrame m mem sp := frame
  have site : readLE mem (rs 4) 8 = base + 1491 := by rw [top]; exact link
  have rsp : rs 4 = sp + 1840#64 + 24 := by rw [top, BitVec.add_assoc]; rfl
  obtain ⟨before, t, path, _, ret, addr, tls, restore, no, writes⟩ :=
    check localFrame.whole rsp (by rw [site]; exact (text.2.1.2 1491 (by decide +kernel)).1)
      script
  refine ⟨valid, t, start.trans (path.tail ret), addr.trans site, tls,
    TemplateArgs.restored top bp status yes restore, no, ?_,
    localFrame.trans (preserved writes (by decide) (by decide))⟩
  exact (writes _ _ (DisjointRead.atOffsets sp (by decide))).trans (same.trans miss)

/-- IsPayToScriptHash runs to RET, preserving the false witness match
byte and returning to offset 1491 with a false result. -/
theorem callP2SH (env : TemplateEnv p m base sp fs pk)
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (miss : readLE m (sp + 1880#64) 1 = 0) :
    CheckedArrives p ⟨base + 1465, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1491 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      t.regs 0 = 0 ∧ readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame m t.mem sp) := by
  apply callP2SHWith env.text env.read env.write env.p2sh.2.1 _ args ptr miss
  intro mem rs fl frame rsp link script
  have image := env.p2sh.after frame
  obtain ⟨data, len, layout, bound⟩ := env.short
  exact
    shortP2SH (f := fl) image.1 (image.2.2.storeField 1840 24 (by decide))
      (Spend.xSlot env.read (by decide)) (Spend.xSlot env.write (by decide))
      rsp link
      (by rw [script]; exact env.size)
      (by rw [script]; exact (env.safe.field 28 4 (by decide)).storeField 1840 24 (by decide))
      (by rw [script]; exact layout.after frame env.safe) bound env.tls
      (env.key.storeField 1840 24 (by decide))
      image.2.1

/-- If the linked witness predicate returns false after the call,
the verifier records the miss and reaches the enabled P2SH check. -/
theorem callWitnessWith (text : TemplateText p m sp base verdictCode)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (ex : UserSpan p.executable (base + 0x26c60) coreAMD64IsWitnessProgram.size)
    (check : ∀ {mem} {rs : Nat → Word} {fl}, Framed m mem sp 2632 →
      rs 4 = sp + 1792#64 + 72 → (readLE mem (rs 4) 8).toNat < 2 ^ 47 → rs 7 = pk →
      Returns p ⟨base + 0x26c60, rs, fl, mem, fs⟩ (ShortReturn rs mem (sp + 1792#64) fs 72))
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (slot : (readLE m (sp + 1896#64) 4).truncate 32 = 1) :
    CheckedArrives p ⟨base + 1791, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame m t.mem sp) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, top, bp, status, yes, script,
      _, _, link, frame⟩ :=
    invokeWitness (f := f) (fs := fs) text.1 text.2.2 read write args ptr
      (canonical ex (by decide +kernel)) text.2.1
  dsimp only at dest thread top bp status yes script link frame
  subst pc seg
  have localFrame : TemplateFrame m mem sp := frame
  have site : readLE mem (rs 4) 8 = base + 1827 := by rw [top]; exact link
  have rsp : rs 4 = sp + 1792#64 + 72 := by rw [top, BitVec.add_assoc]; rfl
  obtain ⟨before, ⟨pc, regs, flags, out, seg⟩, path, _, ret, addr, tls, restore, no, writes⟩ :=
    check localFrame.whole rsp (by rw [site]; exact (text.2.1.2 1827 (by decide +kernel)).1)
      script
  dsimp only at addr tls restore no writes
  rw [site] at addr
  subst pc seg
  have beforeMiss := localFrame.trans (preserved writes (by decide) (by decide))
  have current := text.after beforeMiss.whole
  have found : (readLE out (sp + 1896#64) 4).truncate 32 = 1 := by
    rw [beforeMiss.slot _ _ (by decide) (by decide), slot]
  obtain ⟨_, t, skip, dest, thread, keep, miss, final⟩ :=
    missedWitness (fs := fs) (f := flags) current.1 current.2.2 read
      write (TemplateArgs.restored top bp status yes restore) no found current.2.1
  exact ⟨valid, t, (start.trans (path.tail ret)).trans skip, dest, thread, keep, miss,
    beforeMiss.trans final⟩

/-- IsWitnessProgram returns false through offset 1827. With P2SH
enabled the caller records the miss and reaches the P2SH call site. -/
theorem callWitness (env : TemplateEnv p m base sp fs pk)
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (slot : (readLE m (sp + 1896#64) 4).truncate 32 = 1) :
    CheckedArrives p ⟨base + 1791, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame m t.mem sp) := by
  apply callWitnessWith env.text env.read env.write env.witness.2.1 _ args ptr slot
  intro mem rs fl frame rsp link script
  have image := env.witness.after frame
  obtain ⟨data, len, layout, bound⟩ := env.short
  exact
    shortWitness (f := fl) image.1 (image.2.2.storeField 1792 72 (by decide))
      (Spend.xSlot env.read (by decide)) (Spend.xSlot env.write (by decide))
      rsp link
      (by rw [script]; exact env.size)
      (by rw [script]; exact (env.safe.field 28 4 (by decide)).storeField 1792 72 (by decide))
      (by rw [script]; exact layout.after frame env.safe) bound env.tls
      (env.key.storeField 1792 72 (by decide))
      image.2.1

end BtcLean.Impl.ISA.X86.Verify
