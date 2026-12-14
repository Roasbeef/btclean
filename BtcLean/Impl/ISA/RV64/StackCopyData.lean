import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RV64.StackCopyEntry

/-!
  # Initializing a new RV64 stack element

  The copy constructor compares the source cursors after clearing
  the new header. Equal cursors bypass the payload allocation. Empty
  source and destination ranges bypass both relocation loops.

  Checked claims:
  * For empty data, the allocation link leads to the canary check
    with one empty element and no further calls. Only the stack header
    and the fresh element change.
  * At any insertion offset, the old range and new capacity survive
    the request for the payload and the copy into the new slot.
  * For a nonempty push through 520 bytes, the linked constructor
    clears the new element and requests the exact payload length.
  * The constructor copies one byte inline and calls memmove at
    the pinned stub for every longer payload.
  * After copying, the helper installs a filled element and a stack
    of size one and reaches the guard check.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard a fresh : Word}

private theorem writeWord {v pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64StackCopy.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (run : Text.Mapped base coreRV64StackCopy (store64 m a v) →
      CheckedArrives p ⟨pc, regs, store64 m a v⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, regs, store64 m a v⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m v).trans (mapped i hi)

private theorem first {allow : Word → Prop}
    (h : Span allow a 24) (aligned : a.toNat % 8 = 0) :
    DataAccess allow a 8 := by
  exact ⟨aligned, by simpa using h.field 0 8 (by decide)⟩

local macro "fieldWrite " ex:ident access:ident aligned:ident : tactic =>
  `(tactic|
    (apply writeWord $ex
     · first
       | exact Spend.rvSlot $access $aligned (by decide) (by decide) (by decide)
       | exact first $access $aligned
     · assumption
     intro now
     rv_block now))

private def clear (m : Memory) (fresh : Word) : Memory :=
  let init := store64 (store64 (store64 m (fresh + 0) 0) (fresh + 8) 0) (fresh + 16) 0
  store64 (store64 (store64 init (fresh + 0) 0) (fresh + 16) 0) (fresh + 8) 0

private def install (m : Memory) (stack fresh : Word) : Memory :=
  store64 (store64 (store64 m (stack + 16) (fresh + 24)) (stack + 0) fresh)
    (stack + 8) (fresh + 24)

/-- The helper initializes the fresh element and sets the three stack pointers. -/
def result (m : Memory) (stack fresh : Word) : Memory :=
  install (clear m fresh) stack fresh

set_option maxHeartbeats 2200000 in
-- The copy constructor writes its initial values and then the empty range.
/-- Copying an empty vector reaches the guard check with a one-element
stack and no payload allocation. -/
theorem insert (mapped : Text.Mapped base coreRV64StackCopy m)
    (stackWrite : Span p.writable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (held : Across sp guard r regs) (ptr : regs 10 = fresh)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 446, regs, m⟩ (fun t =>
      t.pc = base + 378 ∧ Kept sp guard r t.regs ∧ t.mem = result m (r 10) fresh) := by
  obtain ⟨keep, last, cap, old, dst, point, offset, src⟩ := held
  rv_block mapped
  rv_block mapped
  rw [src, offset, ptr, show 0 + fresh = fresh from BitVec.zero_add _]
  refine ⟨Spend.rvSlot source va (by decide) (by decide) (by decide), first source va, ?_⟩
  rw [input]
  iterate 3 fieldWrite ex space fa
  rw [ite_eq_left (by simp)]
  rename_i cleared
  rv_block cleared
  iterate 2 fieldWrite ex space fa
  rename_i empty
  rv_block empty
  fieldWrite ex space fa
  rw [old, point, ite_eq_left (by decide)]
  rename_i ready
  rv_block ready
  rv_block ready
  rw [last, point, ite_eq_left (by decide)]
  rv_block ready
  rw [old, ite_eq_left (by decide)]
  rv_block ready
  rw [cap]
  iterate 2
    rw [dst]
    fieldWrite ex stackWrite sa
  rw [dst]
  refine ⟨Spend.rvSlot stackWrite sa (by decide) (by decide) (by decide),
    _, .refl, rfl, keep, ?_⟩
  simp only [result, install, clear, show fresh + 0 = fresh from BitVec.add_zero _,
    show r 10 + 0 = r 10 from BitVec.add_zero _]
  rw [BitVec.add_comm _ fresh]
  rfl

private theorem clear_frame (m : Memory) (fresh : Word) :
    Framed m (clear m fresh) fresh 24 := by
  unfold clear
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem install_frame (m : Memory) (stack fresh : Word) :
    Framed m (install m stack fresh) stack 24 := by
  unfold install
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem cleared (m : Memory) (fresh : Word) :
    Output.Header (clear m fresh) fresh 0 0 0 := by
  unfold clear Output.Header
  conv => lhs; arg 1; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

private theorem installed (m : Memory) (stack fresh : Word) :
    Output.Header (install m stack fresh) stack fresh (fresh + 24) (fresh + 24) := by
  unfold install Output.Header
  conv => lhs; arg 1; arg 2; rw [← show stack + 0 = stack from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The new stack owns a single element with no backing storage. -/
theorem headers {stack : Word} (room : DisjointRead stack 24 fresh 24) (m : Memory) :
    let out := result m stack fresh
    Output.Header out fresh 0 0 0 ∧ Output.Header out stack fresh (fresh + 24) (fresh + 24) :=
  ⟨(cleared m fresh).after (fun i hi =>
    install_frame _ stack fresh _ _ (room.field i 8 hi)), installed ..⟩

/-- The writes preserve all reads outside the two affected headers. -/
theorem result_read {stack : Word} {n : Nat}
    (outside : DisjointRead stack 24 a n) (unused : DisjointRead fresh 24 a n) (m : Memory) :
    readLE (result m stack fresh) a n = readLE m a n := by
  unfold result
  rw [install_frame _ _ _ _ _ outside, clear_frame _ _ _ _ unused]

/-- The stack header allocation has been cleared before copying a nonempty payload. -/
def clearHeader (m : Memory) (fresh : Word) : Memory :=
  store64 (store64 (store64 m fresh 0) (fresh + 8) 0) (fresh + 16) 0

/-- The old begin and end pointers, new capacity and byte offset of
the inserted element survive the first allocation. -/
def AcrossAt (sp guard beginPtr endPtr capacity offset : Word) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = endPtr ∧ regs 9 = capacity ∧ regs 18 = beginPtr ∧
    regs 19 = r 10 ∧ regs 22 = endPtr ∧ regs 23 = offset ∧ regs 24 = r 12

/-- The second allocation keeps both the new base and insertion slot
alongside the old range, source vector and requested length. -/
def AcquiredAt (sp guard beginPtr endPtr capacity dest slot : Word) (n : Nat)
    (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = endPtr ∧ regs 9 = capacity ∧ regs 18 = beginPtr ∧
    regs 19 = r 10 ∧ regs 20 = dest ∧ regs 22 = endPtr ∧ regs 23 = slot ∧ regs 24 = r 12 ∧
    regs 26 = BitVec.ofNat 64 n

variable {beginPtr endPtr capacity dest offset : Word}

/-- The second allocation saves the source vector, payload length,
new element and all the fields needed to install the stack. -/
def Acquired (sp guard fresh : Word) (n : Nat) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 9 = 1 ∧ regs 18 = 0 ∧ regs 19 = r 10 ∧
    regs 20 = fresh ∧ regs 22 = 0 ∧ regs 23 = fresh ∧ regs 24 = r 12 ∧
    regs 26 = BitVec.ofNat 64 n

set_option maxHeartbeats 2200000 in
-- The constructor checks the sign of the length after the three stores.
/-- After the first allocation the helper clears the element header
and requests exactly the nonempty payload length from operator new. -/
theorem requestDataAt {n : Nat} {buf : Word} (mapped : Text.Mapped base coreRV64StackCopy m)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = buf + BitVec.ofNat 64 n)
    (start : readLE m (r 12) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (held : AcrossAt sp guard beginPtr endPtr capacity offset r regs)
    (ptr : regs 10 = dest) (slot : offset + dest = fresh)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 446, regs, m⟩ (fun t =>
      t.pc = base + 0x25ae10 ∧ t.regs 1 = base + 152 ∧ t.regs 10 = BitVec.ofNat 64 n ∧
      AcquiredAt sp guard beginPtr endPtr capacity dest fresh n r t.regs ∧
        t.mem = clearHeader m fresh) := by
  obtain ⟨keep, last, cap, old, dst, point, delta, src⟩ := held
  rv_block mapped
  rv_block mapped
  rw [src, delta, ptr, slot]
  refine ⟨Spend.rvSlot source va (by decide) (by decide) (by decide), first source va, ?_⟩
  rw [input, start]
  iterate 3 fieldWrite ex space fa
  rename_i cleared
  have diff : buf + BitVec.ofNat 64 n - buf = BitVec.ofNat 64 n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have ne : buf + BitVec.ofNat 64 n ≠ buf := by
    intro h
    rw [h, BitVec.sub_self] at diff
    have eq := congrArg BitVec.toNat diff
    change 0 = (BitVec.ofNat 64 n).toNat at eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    omega
  rw [ite_eq_right (by simpa using ne), diff]
  rv_block cleared
  have nonneg : ¬ (BitVec.ofNat 64 n).toInt < BitVec.toInt (0 : Word) := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  rw [ite_eq_right (by simpa using nonneg)]
  rv_block cleared
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl⟩
  exact ⟨keep, last, cap, old, dst, rfl, point, rfl, src, rfl⟩

/-- The first element of a new stack has offset zero. The linked
request for its data uses the length of the source vector. -/
theorem requestData {n : Nat} {buf : Word} (mapped : Text.Mapped base coreRV64StackCopy m)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = buf + BitVec.ofNat 64 n)
    (start : readLE m (r 12) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (held : Across sp guard r regs) (ptr : regs 10 = fresh)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 446, regs, m⟩ (fun t =>
      t.pc = base + 0x25ae10 ∧ t.regs 1 = base + 152 ∧ t.regs 10 = BitVec.ofNat 64 n ∧
      Acquired sp guard fresh n r t.regs ∧ t.mem = clearHeader m fresh) :=
  requestDataAt (beginPtr := 0) (endPtr := 0) (capacity := 1) (offset := 0)
    mapped source va space fa input start pos bound held ptr (BitVec.zero_add _) ex

/-- The first and last pointers describe the fresh allocation. The
middle pointer stays at the start until the copy is complete. -/
def prepared (m : Memory) (fresh ptr : Word) (n : Nat) : Memory :=
  store64 (store64 (store64 m fresh ptr) (fresh + 8) ptr) (fresh + 16) (ptr + BitVec.ofNat 64 n)

/-- The element data copy retains the old range and insertion slot
for moving the earlier headers after the call. -/
def CopyingAt (sp guard beginPtr endPtr capacity dest slot ptr : Word) (n : Nat)
    (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = endPtr ∧ regs 9 = capacity ∧ regs 18 = beginPtr ∧
    regs 19 = r 10 ∧ regs 20 = dest ∧ regs 22 = endPtr ∧ regs 23 = slot ∧ regs 24 = ptr ∧
    regs 25 = BitVec.ofNat 64 n ∧ regs 26 = ptr + BitVec.ofNat 64 n

/-- A single byte is copied inline. A longer payload reaches the memmove
stub with its destination, source and length in the argument registers. -/
def CopySiteAt (base sp guard beginPtr endPtr capacity dest fresh buf ptr : Word)
    (n : Nat) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  CopyingAt sp guard beginPtr endPtr capacity dest fresh ptr n r t.regs ∧
    if n = 1 then
      t.pc = base + 196 ∧
      Copy.Prefix (prepared m fresh ptr n) t.mem buf ptr n n
    else
      t.pc = base + -5882670 ∧ t.regs 1 = base + 196 ∧ t.regs 10 = ptr ∧
      t.regs 11 = buf ∧ t.regs 12 = BitVec.ofNat 64 n ∧ t.mem = prepared m fresh ptr n

/-- The copy continuation retains the element and byte allocations,
their length, the stack object and the original caller registers. -/
def Copying (sp guard fresh ptr : Word) (n : Nat) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 9 = 1 ∧ regs 18 = 0 ∧ regs 19 = r 10 ∧
    regs 20 = fresh ∧ regs 22 = 0 ∧ regs 23 = fresh ∧ regs 24 = ptr ∧
    regs 25 = BitVec.ofNat 64 n ∧ regs 26 = ptr + BitVec.ofNat 64 n

/-- A single byte is copied inline. A longer payload reaches the memmove
stub with its destination, source and length in the argument registers. -/
def CopySite (base sp guard fresh buf ptr : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  CopySiteAt base sp guard 0 0 1 fresh fresh buf ptr n r m t

set_option maxHeartbeats 1800000 in
-- Check the three header writes and the two destinations of the size test.
/-- After the second allocation the constructor initializes the header.
It copies one byte inline or calls the linked memmove stub with the exact
source, destination and length for a larger payload. -/
theorem copyDataAt {n : Nat} {buf dstPtr : Word}
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (read : Span p.readable buf n) (write : Span p.writable dstPtr n)
    (apart : DisjointRead dstPtr n buf n)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = buf + BitVec.ofNat 64 n)
    (start : readLE m (r 12) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (held : AcquiredAt sp guard beginPtr endPtr capacity dest fresh n r regs)
    (ptr : regs 10 = dstPtr)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 152, regs, m⟩
      (CopySiteAt base sp guard beginPtr endPtr capacity dest fresh buf dstPtr n r m) := by
  obtain ⟨keep, last, cap, old, dst, saved, point, dest, src, size⟩ := held
  rv_block mapped
  rw [src, dest, size, ptr, start, input, BitVec.add_comm (BitVec.ofNat 64 n)]
  refine ⟨first source va, Spend.rvSlot source va (by decide) (by decide) (by decide), ?_⟩
  fieldWrite ex space fa
  rw [dest, ptr]
  fieldWrite ex space fa
  rw [dest]
  fieldWrite ex space fa
  rename_i written
  have diff : buf + BitVec.ofNat 64 n - buf = BitVec.ofNat 64 n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have small : ((BitVec.ofNat 64 n).toInt ≤ (1 : Word).toInt) ↔ n ≤ 1 := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    split_ifs <;> omega
  rw [diff, ptr]
  by_cases one : n ≤ 1
  · rw [ite_eq_left (by simpa only [decide_eq_true_eq, small] using one)]
    rv_block written
    have eq : n = 1 := by omega
    subst n
    rw [ite_eq_right (by decide)]
    rv_block written
    rw [ptr]
    refine ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, ?_⟩
    have updated : Text.Mapped base coreRV64StackCopy
        (storeLE 1 (prepared m fresh dstPtr 1) dstPtr
          (readLE (prepared m fresh dstPtr 1) buf 1)) := by
      intro i hi
      exact (write.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (written i hi)
    rv_block updated
    refine ⟨_, .refl, ⟨keep, last, cap, old, dst, saved, point, dest, rfl, rfl, rfl⟩, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨rfl, ?_⟩
    simpa only [Tokenizer.word, BitVec.add_zero] using
      (Copy.start (m := prepared m fresh dstPtr 1)).advance apart (by decide) (by decide)
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, small] using one)]
  rv_block written
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, ⟨keep, last, cap, old, dst, saved, point, dest, rfl, rfl, rfl⟩, ?_⟩
  rw [ite_eq_right (by omega)]
  exact ⟨rfl, rfl, ptr, rfl, rfl, rfl⟩

/-- A first insertion copies the bytes into the element at the
base of the new allocation. -/
theorem copyData {n : Nat} {buf dstPtr : Word}
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (read : Span p.readable buf n) (write : Span p.writable dstPtr n)
    (apart : DisjointRead dstPtr n buf n)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = buf + BitVec.ofNat 64 n)
    (start : readLE m (r 12) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (held : Acquired sp guard fresh n r regs) (ptr : regs 10 = dstPtr)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 152, regs, m⟩ (CopySite base sp guard fresh buf dstPtr n r m) :=
  copyDataAt (beginPtr := 0) (endPtr := 0) (capacity := 1) (dest := fresh)
    mapped read write apart source va space fa input start pos bound held ptr ex

/-- The middle pointer advances by the copied length and the stack
receives one initialized element. -/
def published (m : Memory) (stack fresh ptr : Word) (n : Nat) : Memory :=
  install (store64 m (fresh + 8) (ptr + BitVec.ofNat 64 n)) stack fresh

set_option maxHeartbeats 1600000 in
-- The null original stack leaves both relocation ranges empty.
/-- With either byte copy complete, the helper commits the element
and the stack size and reaches the guard check. -/
theorem publish {ptr : Word} {n : Nat} (mapped : Text.Mapped base coreRV64StackCopy m)
    (stackWrite : Span p.writable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (held : Copying sp guard fresh ptr n r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 196, regs, m⟩ (fun t =>
      t.pc = base + 378 ∧ Kept sp guard r t.regs ∧
      t.mem = published m (r 10) fresh ptr n) := by
  obtain ⟨keep, last, cap, old, dst, saved, point, dest, start, len, limit⟩ := held
  rv_block mapped
  rw [dest, start, len]
  fieldWrite ex space fa
  rw [old, point, ite_eq_left (by decide)]
  rename_i ready
  rv_block ready
  rv_block ready
  rw [last, point, ite_eq_left (by decide)]
  rv_block ready
  rw [old, ite_eq_left (by decide)]
  rv_block ready
  rw [cap]
  iterate 2
    rw [dst]
    fieldWrite ex stackWrite sa
  rw [dst]
  refine ⟨Spend.rvSlot stackWrite sa (by decide) (by decide) (by decide),
    _, .refl, rfl, keep, ?_⟩
  simp only [published, install, saved,
    show r 10 + 0 = r 10 from BitVec.add_zero _]
  rw [BitVec.add_comm _ fresh]
  rfl

/-- Clearing the fresh header leaves all outside reads unchanged. -/
theorem clearHeader_frame (m : Memory) (fresh : Word) :
    Framed m (clearHeader m fresh) fresh 24 := by
  unfold clearHeader
  iterate 2 apply Framed.write (by decide)
  conv => arg 2; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Preparing the element changes only its three pointer fields. -/
theorem prepared_frame (m : Memory) (fresh ptr : Word) (n : Nat) :
    Framed m (prepared m fresh ptr n) fresh 24 := by
  unfold prepared
  iterate 2 apply Framed.write (by decide)
  conv => arg 2; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Before copying, both cursors point to the start of the new buffer. -/
theorem prepared_header (m : Memory) (fresh ptr : Word) (n : Nat) :
    Output.Header (prepared m fresh ptr n) fresh ptr ptr (ptr + BitVec.ofNat 64 n) := by
  unfold prepared Output.Header
  conv => lhs; arg 1; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]
  exact ⟨by simpa using Scan.read_eight m fresh ptr, trivial⟩

/-- Publication advances the element's cursor to the end and installs
a one-element stack without changing the element's allocation. -/
theorem published_headers {stack ptr : Word} {n : Nat}
    (room : DisjointRead stack 24 fresh 24)
    (head : Output.Header m fresh ptr ptr (ptr + BitVec.ofNat 64 n)) :
    Output.Header (published m stack fresh ptr n) fresh ptr (ptr + BitVec.ofNat 64 n)
        (ptr + BitVec.ofNat 64 n) ∧
      Output.Header (published m stack fresh ptr n) stack fresh (fresh + 24) (fresh + 24) := by
  unfold published
  refine ⟨Output.Header.after ?_ (fun i hi => install_frame _ _ _ _ _ (room.field i 8 hi)),
    installed _ _ _⟩
  unfold Output.Header at *
  conv => lhs; arg 1; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]
  exact ⟨by simpa using head.1, head.2.2⟩

/-- Publication preserves every read outside the stack and element headers. -/
theorem published_read {stack ptr : Word} {n k : Nat}
    (st : DisjointRead stack 24 a k) (elem : DisjointRead fresh 24 a k) (m : Memory) :
    readLE (published m stack fresh ptr n) a k = readLE m a k := by
  rw [published, install_frame _ _ _ _ _ st, store64]
  exact (elem.storeField 8 8 (by decide)).read_store _ _

end BtcLean.Impl.ISA.RV64.StackCopy
