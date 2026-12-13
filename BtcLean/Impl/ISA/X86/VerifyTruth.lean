import BtcLean.Impl.ISA.X86.VerifyReject
import BtcLean.Impl.ISA.Core.Output
import BtcLean.Script.Bool

/-!
  # Boolean conversion in x86-64 VerifyScript

  The compiled loop increments a 32-bit index over zero bytes. On
  the first nonzero byte it tests for a final sign bit in isolation.

  Checked claims:
  * The scan advances within the item and terminates.
  * It branches according to castToBool, including negative zero.
  * Restoring the saved locking script pointer leaves memory unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word word_pred)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs data stop : Word} {i n : Nat} {op : UInt8} {tail : List UInt8}

private def truthBytes := isa_region coreAMD64VerifyScript 0 960

/-- The verifier prefix through the negative-zero branch. -/
def truthCode := truthBytes.val

/-- The scan is read from the linked VerifyScript image. -/
theorem truthCode_eq : truthCode = region coreAMD64VerifyScript 0 960 :=
  truthBytes.property

/-- Writing a loaded word back to its own address preserves every byte. -/
theorem restoreWord (m : Memory) (a : Word) : storeLE 8 m a (readLE m a 8) = m := by
  funext x
  by_cases small : (x - a).toNat < 8
  · simp only [storeLE, ite_eq_left small]
    have addr : m x = m (a + BitVec.ofNat 64 (x - a).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    apply Eq.trans _ addr.symm
    generalize (x - a).toNat = k at small ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases k <;> interval_cases j <;> simp [readLE]
  · simp only [storeLE, ite_eq_right small]

/-- The scan decides which verifier continuation to take. It uses only
RAX, RCX, RDX and RSI as scratch registers. -/
def Choice (base fs : Word) (r : Nat → Word) (m : Memory) (value : Bool) (t : State) : Prop :=
  t.pc = (if value then base + 950 else base + 592) ∧ t.mem = m ∧ t.fsBase = fs ∧
  ∀ j, 2 < j → j ≠ 6 → t.regs j = r j

/-- RDX and RAX hold the current index. RSI counts the bytes in the whole item. -/
def Index (r : Nat → Word) (data : Word) (n i : Nat) : Prop :=
  r 7 = data ∧ r 6 = word n ∧ r 0 = word i ∧ r 2 = word i

private theorem zeroByte (x : UInt8) :
    ((word x.toNat).truncate 8 |>.signExtend 64 |>.truncate 32 |>.zeroExtend 64) = 0 ↔ x = 0 := by
  rw [← UInt8.toBitVec_inj]
  change ((((BitVec.ofNat 64 x.toBitVec.toNat).truncate 8).signExtend 64).truncate 32).zeroExtend
    64 = 0 ↔ x.toBitVec = 0
  rw [BitVec.ofNat_toNat]
  bv_decide

private theorem negativeByte (x : UInt8) :
    word x.toNat <<< 56 = (BitVec.zeroExtend 64 (-128 : BitVec 8) <<< 56) ↔ x = 128 := by
  rw [← UInt8.toBitVec_inj]
  change BitVec.ofNat 64 x.toBitVec.toNat <<< 56 = _ ↔ x.toBitVec = 128
  rw [BitVec.ofNat_toNat]
  bv_decide

private theorem zright (x : Word) : x + 0 = x := BitVec.add_zero _
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

private theorem readItem (mapped : Mapped base truthCode m)
    (ex : UserSpan p.executable base truthCode.size)
    (view : ScriptRange m (data + word i) stop (op :: tail))
    (read : UserSpan p.readable (data + word i) (op :: tail).length)
    (index : Index r data n i) :
    CheckedArrives p ⟨base + 911, r, f, m, fs⟩ (fun t =>
      t.pc = (if op = 0 then base + 896 else base + 919) ∧
      t.mem = m ∧ t.fsBase = fs ∧ t.regs 1 = word op.toNat ∧ ∀ j, j ≠ 1 → t.regs j = r j) := by
  x86_block mapped
  simp only [zeroAdd, zright, index.1, index.2.2.1, view.opcode, beq_iff_eq, zeroByte]
  refine ⟨by simpa using read.field 0 1 (by simp), ?_⟩
  have check : (if op = 0 then base + 896 else base + 919).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 896 (by decide +kernel)).1
    · exact (ex.2 919 (by decide +kernel)).1
  refine ⟨check, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j h
  simp [put_apply, h]

private theorem advanceZero (mapped : Mapped base truthCode m)
    (ex : UserSpan p.executable base truthCode.size) (index : Index r data n i)
    (lt : i < n) (bound : n < 2 ^ 31) :
    CheckedArrives p ⟨base + 896, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 < n then base + 911 else base + 592) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Index t.regs data n (i + 1) ∧
      ∀ j, 2 < j → j ≠ 6 → t.regs j = r j) := by
  obtain ⟨reg, size, _, pos⟩ := index
  have inc : ((word i + 1).truncate 32).zeroExtend 64 = word (i + 1) := by
    change ((word i + word 1).truncate 32).zeroExtend 64 = _
    rw [word, word, ← BitVec.ofNat_add]
    exact Count.zeroWord (by omega)
  have test : (word (i + 1)).toNat < (word n).toNat ↔ i + 1 < n := by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  x86_block mapped
  simp only [zeroAdd, pos, size, inc, test]
  simp only [show ((!decide (i + 1 < n)) = true) ↔ (¬i + 1 < n) by simp, ite_not]
  have check : (if i + 1 < n then base + 911 else base + 592).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 911 (by decide +kernel)).1
    · exact (ex.2 592 (by decide +kernel)).1
  refine ⟨check, _, .refl, rfl, rfl, rfl, ⟨reg, size, rfl, rfl⟩, ?_⟩
  intro j h _
  simp [put_apply, show j ≠ 0 by omega, show j ≠ 2 by omega]

private theorem signTest (x y : Word) (last sign : Prop) [Decidable last] [Decidable sign] :
    (!(BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      ((x &&& ~~~255 ||| if last then 1 else 0) &&&
      (y &&& ~~~255 ||| if sign then 1 else 0))))) == 0)) = true ↔ last ∧ sign := by
  by_cases h : last <;> by_cases g : sign <;> simp only [h, g, ↓reduceIte] <;> bv_decide

private theorem nonzero (mapped : Mapped base truthCode m)
    (ex : UserSpan p.executable base truthCode.size) (index : Index r data n i)
    (bp : r 5 = sp + 2624) (saved : r 11 = readLE m (sp + 1928#64) 8)
    (write : UserSpan p.writable sp 2632) (byte : r 1 = word op.toNat) (nz : op ≠ 0)
    (len : n = i + tail.length + 1) (bound : n < 2 ^ 31) :
    CheckedArrives p ⟨base + 919, r, f, m, fs⟩
      (Choice base fs r m (Script.castToBool (op :: tail))) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, saved, restoreWord]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_block mapped
  have test : word n - 1 = word i ↔ tail = [] := by
    rw [BitVec.sub_eq_add_neg, len, word_pred, ← BitVec.toNat_inj, word, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← List.length_eq_zero_iff]
    omega
  simp only [index.2.1, index.2.2.1, byte, beq_iff_eq, test, signTest]
  have neg := negativeByte op
  by_cases h : tail = [] ∧ op = 128
  · have hit := And.intro h.1 (neg.mpr h.2)
    rw [ite_eq_left (by exact hit)]
    refine ⟨(ex.2 592 (by decide +kernel)).1, _, .refl, ?_, rfl, rfl, ?_⟩
    · simp [h.1, h.2, Script.castToBool]
    · intro j hj g
      simp [put_apply, g, show j ≠ 0 by omega, show j ≠ 2 by omega]
  · have miss :
        ¬(tail = [] ∧ word op.toNat <<< 56 = BitVec.zeroExtend 64 (-128 : BitVec 8) <<< 56) :=
      fun eq => h ⟨eq.1, neg.mp eq.2⟩
    rw [ite_eq_right (by exact miss)]
    refine ⟨(ex.2 950 (by decide +kernel)).1, _, .refl, ?_, rfl, rfl, ?_⟩
    · simp [Script.castToBool, nz, h]
    · intro j hj g
      simp [put_apply, g, show j ≠ 0 by omega, show j ≠ 2 by omega]

/-- Starting with any nonempty suffix, the checked byte loop terminates
at the branch selected by castToBool. Each zero advances the index
without overflow. The first nonzero byte ends the scan. -/
theorem scanItem (mapped : Mapped base truthCode m)
    (ex : UserSpan p.executable base truthCode.size)
    (view : ScriptRange m (data + word i) stop (op :: tail))
    (read : UserSpan p.readable (data + word i) (op :: tail).length)
    (index : Index r data n i) (len : n = i + tail.length + 1) (bound : n < 2 ^ 31)
    (bp : r 5 = sp + 2624) (saved : r 11 = readLE m (sp + 1928#64) 8)
    (write : UserSpan p.writable sp 2632) :
    CheckedArrives p ⟨base + 911, r, f, m, fs⟩
      (Choice base fs r m (Script.castToBool (op :: tail))) := by
  induction tail generalizing op i r f
  all_goals
    obtain ⟨valid, ⟨pc, rs, flags, heap, seg⟩, start, dest, same, tls, byte, held⟩ :=
      readItem (fs := fs) (f := f) mapped ex view read index
    dsimp only at dest same tls byte held
    subst heap seg
    have current : Index rs data n i := by
      simpa (disch := decide) only [Index, held] using index
    by_cases nz : op ≠ 0
    · rw [ite_eq_right nz] at dest
      subst pc
      obtain ⟨_, t, path, addr, mem, thread, keep⟩ :=
        nonzero (fs := fs) (f := flags) mapped ex current ((held 5 (by decide)).trans bp)
          ((held 11 (by decide)).trans saved) write byte nz len bound
      exact ⟨valid, t, start.trans path, addr, mem, thread, fun j h g =>
        (keep j h g).trans (held j (by omega))⟩
    have zero : op = 0 := by simpa using nz
    subst op
    rw [Script.castToBool_zero_cons]
    rw [ite_eq_left rfl] at dest
    subst pc
    obtain ⟨_, ⟨addr, regs, fl, out, seg⟩, next, target, mem, thread, idx, keep⟩ :=
      advanceZero (fs := fs) (f := flags) mapped ex current (by omega) bound
    dsimp only at target mem thread idx keep
    subst out seg
    have kept (j : Nat) (h : 2 < j) (g : j ≠ 6) : regs j = r j :=
      (keep j h g).trans (held j (by omega))
  · rw [ite_eq_right (by simp at len; omega)] at target
    exact ⟨valid, _, start.trans next, target, rfl, rfl, kept⟩
  · rename_i head rest ih _
    rw [ite_eq_left (by simp at len; omega)] at target
    subst addr
    have align : data + word (i + 1) = data + word i + word 1 := by
      rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
    have later : ScriptRange m (data + word (i + 1)) stop (head :: rest) := by
      rw [align]
      exact view.drop (k := 1) (by simp)
    have span : UserSpan p.readable (data + word (i + 1)) (head :: rest).length := by
      rw [align]
      exact read.field 1 _ (by simp; omega)
    obtain ⟨_, t, path, result, memory, thread, keep⟩ :=
      ih (f := fl) later span idx (by simp at len; omega)
        ((kept 5 (by decide) (by decide)).trans bp)
        ((kept 11 (by decide) (by decide)).trans saved)
    exact ⟨valid, t, start.trans (next.trans path), result, memory, thread,
      fun j h g => (keep j h g).trans (kept j h g)⟩

variable {first last err : Word} {bytes : List UInt8}

/-- The verifier retains the two bounds of the main stack, its live
registers and the interpreter result across the Boolean test. -/
def TopChoice (base sp fs err first last : Word) (m : Memory) (value : Bool) (t : State) : Prop :=
  t.pc = (if value then base + 950 else base + 592) ∧ t.mem = m ∧ t.fsBase = fs ∧
  Live sp err t.regs ∧ t.regs 3 = last ∧ t.regs 13 = first ∧ t.regs 12 = 1

private theorem takeChoice (mapped : Mapped base truthCode m)
    (ex : UserSpan p.executable base truthCode.size)
    (view : ScriptRange m (data + word 0) stop (op :: tail))
    (read : UserSpan p.readable (data + word 0) (op :: tail).length)
    (bound : (op :: tail).length < 2 ^ 31)
    (index : Index r data (op :: tail).length 0)
    (live : Live sp err r) (saved : r 11 = readLE m (sp + 1928#64) 8)
    (write : UserSpan p.writable sp 2632)
    (stack : r 3 = last) (beginPtr : r 13 = first) (ok : r 12 = 1) :
    CheckedArrives p ⟨base + 911, r, f, m, fs⟩
      (TopChoice base sp fs err first last m (Script.castToBool (op :: tail))) := by
  obtain ⟨valid, t, path, addr, mem, thread, keep⟩ :=
    scanItem (f := f) (fs := fs) mapped ex view read index (by simp) bound live.2.1 saved write
  refine ⟨valid, t, path, addr, mem, thread, ?_, (keep 3 (by decide) (by decide)).trans stack,
    (keep 13 (by decide) (by decide)).trans beginPtr, (keep 12 (by decide) (by decide)).trans ok⟩
  simpa (disch := decide) only [Live, keep] using live

/-- After the second interpreter succeeds with at least one item, the
verifier reads the top vector, scans its contents and branches according
to castToBool. An empty vector selects the false path directly. -/
theorem topItem (mapped : Mapped base truthCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624)
    (status : r 15 = err) (yes : r 0 = 1)
    (beginPtr : readLE m (sp + 1984#64) 8 = first)
    (endPtr : readLE m (sp + 1992#64) 8 = last) (ne : first ≠ last)
    (lo : UserSpan p.readable (last + -24) 8) (hi : UserSpan p.readable (last + -16) 8)
    (start : readLE m (last + -24) 8 = data) (finish : readLE m (last + -16) 8 = stop)
    (view : ScriptRange m data stop bytes) (read : UserSpan p.readable data bytes.length)
    (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩
      (TopChoice base sp fs err first last m (Script.castToBool bytes)) := by
  x86_block mapped
  simp only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [yes, beginPtr, endPtr, ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_right (by simpa using ne)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨lo, hi, Spend.xSlot access (by decide), ?_⟩
  simp only [BitVec.reduceNeg] at start finish
  rw [start, finish]
  cases bytes with
  | nil =>
    rw [view.empty.mpr rfl, ite_eq_right (by simp)]
    x86_block mapped 592
    exact ⟨(ex.2 592 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, bp, status⟩,
      rfl, rfl, rfl⟩
  | cons op tail =>
    have nonempty : stop ≠ data := fun h => List.cons_ne_nil _ _ (view.empty.mp h)
    rw [ite_eq_left (by simpa using nonempty), view.distance]
    have current : ScriptRange m (data + word 0) stop (op :: tail) := by
      rw [show data + word 0 = data from BitVec.add_zero _]
      exact view
    have span : UserSpan p.readable (data + word 0) (op :: tail).length := by
      rw [show data + word 0 = data from BitVec.add_zero _]
      exact read
    exact takeChoice mapped ex current span view.bound ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, bp, status⟩ rfl write rfl rfl rfl

/-- A single allocated stack element suffices for the top test. Its
payload may be empty, in which case no payload access is necessary. -/
theorem singleItem {fresh : Word} (mapped : Mapped base truthCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624)
    (status : r 15 = err) (yes : r 0 = 1)
    (stack : Output.Header m (sp + 1984#64) fresh (fresh + 24) (fresh + 24))
    (element : UserSpan p.readable fresh 24)
    (start : readLE m fresh 8 = data) (finish : readLE m (fresh + 8) 8 = stop)
    (view : ScriptRange m data stop bytes) (read : UserSpan p.readable data bytes.length)
    (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩
      (TopChoice base sp fs err fresh (fresh + 24) m (Script.castToBool bytes)) := by
  have last : readLE m (sp + 1992#64) 8 = fresh + 24 := by
    have h := stack.2.1
    rw [BitVec.add_assoc] at h
    exact h
  have pos : fresh + 24 + -24 = fresh := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
  have next : fresh + 24 + -16 = fresh + 8 := by
    rw [BitVec.add_assoc]
    rfl
  refine topItem mapped access write top bp status yes stack.1 last ?_ ?_ ?_
    (by rw [pos]; exact start) (by rw [next]; exact finish) view read ex
  · intro equal
    have h := congrArg (· - fresh) equal
    rw [BitVec.sub_self, BitVec.add_comm fresh, BitVec.add_sub_cancel] at h
    exact absurd h (by decide)
  · rw [pos]
    simpa using element.field 0 8 (by decide)
  · rw [next]
    exact Spend.xSlot element (by decide)

end BtcLean.Impl.ISA.X86.Verify
