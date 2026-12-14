import BtcLean.Impl.ISA.X86.EngineWitnessTrueReply

/-!
  # The x86-64 equality handler's boolean representation

  Checked claims:
  * False uses a nil slice and no new storage.
  * True uses a fresh one-byte object. The linked code writes one
    after the modeled allocator has zeroed the byte.
  * The engine, old array, caller storage and code remain intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {s t : State} {bit : Bool} {a : Word} {n : Nat}

/-- The empty slice has a null pointer. A match uses window six. -/
def boolPtr (bit : Bool) : Word := if bit then window 6 else 0

/-- Both the length and capacity are the bit as a machine word. -/
def boolLen (bit : Bool) : Word := if bit then 1 else 0

/-- Only the true path pushes a new link, allocates and writes a byte. -/
def boolHeap (m : Memory) (bit : Bool) : Memory :=
  if bit then
    storeLE 1 (storeLE 1 (storeLE 8 m (equalFrame + 288) (btcdAMD64OpcodeEqualBase + 142))
      (window 6) 0) (window 6) 1
  else m

/-- The two byte stores and return link leave caller and earlier
allocation reads intact outside the link slot. -/
theorem boolHeap_keep (bit : Bool) (m : Memory) (live : RV64.Span (prior 6) a n)
    (link : DisjointRead (equalFrame + 288) 8 a n) :
    readLE (boolHeap m bit) a n = readLE m a n := by
  have gap := trueSpace.apart live
  cases bit
  · rfl
  simp only [boolHeap, ↓reduceIte, gap.read_store, link.read_store]

/-- Every protected byte of the original caller and images survives
the comparison handler's choice of boolean representation. -/
theorem boolHeap_kept {heap : Memory} (bit : Bool)
    (kept : Core.Heap.Preserved live old 296 m heap) :
    Core.Heap.Preserved live old 296 m (boolHeap heap bit) := by
  intro a n held gap
  exact (boolHeap_keep bit heap
    (held.mono fun _ h => lt_of_lt_of_le h.1 (by decide : 0x4000000 ≤ (window 6).toNat))
    (outside (by decide) (by decide) held gap)).trans (kept a n held gap)

/-- At the common branch target the stack pointer and BP still
name the active comparison frame. Its input slice encodes the bit. -/
structure Encoded (bit : Bool) (s t : State) : Prop where
  /-- Only a match requires the single typed object response. -/
  via : if bit then
      ∃ req back, CheckedTrace permissions s req ∧ req.pc = btcdAMD64NewObjectBase ∧
        TrueReply req back ∧ back.pc = btcdAMD64OpcodeEqualBase + 142 ∧
        CheckedTrace permissions back t
    else CheckedTrace permissions s t
  /-- Both branches join the stack insertion. -/
  pc : t.pc = btcdAMD64OpcodeEqualBase + 153
  /-- The stack and frame pointers are restored. -/
  stack : t.regs 4 = equalFrame + 296 ∧ t.regs 5 = equalFrame + 400
  /-- The Go thread and TLS survive. -/
  thread : t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase
  /-- The zero vector is intact. -/
  zero : t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The slice contains zero or one byte. -/
  data : t.regs 0 = boolLen bit ∧ t.regs 1 = boolPtr bit
  /-- The only new stores are the link and the two byte stores on success. -/
  mem : t.mem = boolHeap s.mem bit

/-- An inequality produces the empty slice without a runtime call. -/
theorem Compared.empty (run : Compared v s) (code : EqualCode v.mem)
    (miss : (s.regs 0).truncate 8 = 0) : ∃ out, Encoded false s out := by
  have image := Eval.preserve run.trace code.equal.1 code.equal.2.1
  obtain ⟨_, pc, rsp, bp, g, _, lo, hi, _⟩ := run
  have raw := equalFalse (fs := s.fsBase) (f := s.flags) image code.equal.2.1 miss
  rw [← pc] at raw
  obtain ⟨_, t, path, addr, top, base, th, seg, l, r, len, ptr, mem⟩ := raw
  exact ⟨t, path, addr, ⟨top.trans rsp, base.trans bp⟩, ⟨th.trans g, seg⟩,
    ⟨l.trans lo, r.trans hi⟩, ⟨len, ptr⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
