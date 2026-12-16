import BtcLean.Impl.ISA.X86.EvalCompactWidth

/-!
  # Measured SHA calls inside the CompactSize writer

  Each call stores a scalar in a local slot and pushes the matching
  return address immediately below the compact frame.

  Checked claims:
  * The direct, FD and FE calls reach the same SHA entry
    with their exact source, length, receiver and saved registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Compact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The local scalar followed by the link of a checked writer call. -/
def writeMem (m : Memory) (sp src : Word) (len : Nat) (v link : Word) : Memory :=
  storeLE 8 (storeLE len m src v) (sp - 8) link

/-- The exact SHA entry after one scalar moves into local storage. -/
def AtWrite (m : Memory) (base sp fs : Word) (r : Nat → Word) (src : Word)
    (len : Nat) (v link : Word) (t : State) : Prop :=
  t.pc = base + 6545776 ∧ t.fsBase = fs ∧ t.mem = writeMem m sp src len v link ∧
    t.regs 4 = sp - 8 ∧ t.regs 7 = r 5 ∧ t.regs 6 = src ∧ t.regs 2 = word len ∧
    t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
    t.regs 14 = r 14 ∧ t.regs 15 = r 15

/-- The direct count call writes the low byte of RSI and passes its
address and length one to the original SHA receiver. -/
theorem short (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp) (receiver : r 7 = r 5)
    (write : UserSpan p.writable (sp + 6) 1) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 6545776).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 192, r, f, m, fs⟩
      (AtWrite m base sp fs r (sp + 6) 1 (r 6) (base + 212)) := by
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := r 6) code ex write
  x86_block stored
  simp only [top, zeroAdd, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, receiver, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The medium call writes the FD marker, then passes the address of
that one byte to the SHA receiver. -/
theorem marker (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp) (receiver : r 7 = r 5)
    (write : UserSpan p.writable (sp + 7) 1) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 6545776).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 144, r, f, m, fs⟩
      (AtWrite m base sp fs r (sp + 7) 1 253 (base + 164)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := 253) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, receiver, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The payload call recovers the receiver from RBP and passes the
low two bytes of the saved count in RBX. -/
theorem payload (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp)
    (write : UserSpan p.writable (sp + 10) 2) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 6545776).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 164, r, f, m, fs⟩
      (AtWrite m base sp fs r (sp + 10) 2 (r 3) (base + 187)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := r 3) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The large call writes the FE marker, then passes the address of
that one byte to the SHA receiver. -/
theorem marker32 (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp) (receiver : r 7 = r 5)
    (write : UserSpan p.writable (sp + 9) 1) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 6545776).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 67, r, f, m, fs⟩
      (AtWrite m base sp fs r (sp + 9) 1 254 (base + 87)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := 254) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, receiver, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The payload call recovers the receiver from RBP and passes the
low four bytes of the saved count in RBX. -/
theorem payload32 (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp)
    (write : UserSpan p.writable (sp + 12) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 6545776).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 87, r, f, m, fs⟩
      (AtWrite m base sp fs r (sp + 12) 4 (r 3) (base + 109)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := r 3) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Compact
