import BtcLean.Impl.ISA.X86.EngineWitnessHashMapped
import BtcLean.Impl.ISA.X86.ExecuteHashSaved

/-!
  # Reaching runtime.newobject from the checked x86-64 P2PKH call

  Checked claims:
  * The linked nipN frame fits beneath the dispatcher and its
    guard checks pass on the reached goroutine.
  * The actual third stack slot supplies the allocation caller.
    The original two items and both script images remain live.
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

/-- The frame starts 400 bytes below opcodeHash160's pushed return link. -/
def hashFrame : Word := dupBase (child old) + (-272)

/-- The hash caller spills the duplicate's three header words and
calls runtime.newobject with a depth of two. -/
abbrev AtRequest (sig : List UInt8) (signature key : Script.Token) (v out : State) : Prop :=
  HashBeforeNew permissions hashFrame (window 0)
    (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
    (sliceCapacity signature.byteSize sig.length key.opcode) 2 v out

/-- The entire scratch area lies below the caller frame and is
separate from the allocated engine. -/
theorem frameApart : DisjointRead hashFrame 448 (window 0) 440 :=
  separate (by decide) (by decide) (by decide)

/-- The checked first call and the mapped handler reach the allocator
with the original dispatcher link and the header now at depth two. -/
theorem HashRunAt.allocateOn
    (guardAt : readLE m (0x6000 + 16) 8 = 0x7000)
    (image : ParserImage permissions live m old 0x6000)
    (helper : Loaded live old m btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size))
    (run : HashRunAt m i sig h signature key v)
    (code : Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)) :
    ∃ out, AtRequest sig signature key v out ∧
      SliceAt out.mem (window 0 + 288) (window 2) 2 1003 ∧
      readLE v.mem (hashFrame + 400) 8 = btcdAMD64DispatchOpcodeBase + 2437 ∧
      Core.Heap.Preserved live old 296 m v.mem := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, fields, _, call⟩, _, _, _, _, _, copy⟩ := run
  have thread : v.regs 14 = 0x6000 := call.thread.1
  have guard : readLE v.mem (v.regs 14 + 16) 8 = 0x7000 := by
    rw [thread]
    exact (call.kept _ _ image.guard image.apart).trans guardAt
  have head : SliceAt v.mem (window 0 + 288) (window 2) (word (2 + 1)) 1003 :=
    ⟨(call.engine 288 8 (by decide)).trans fields.header.1,
      (call.engine 296 8 (by decide)).trans fields.header.2.1,
      (call.engine 304 8 (by decide)).trans fields.header.2.2⟩
  have space : UserSpan permissions.writable hashFrame 448 := writable (by decide) (by decide)
  have engine : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have nip := helper.after call.kept
  obtain ⟨t, pop⟩ := hashPop code.1 code.2.1 nip.1 nip.2.1 space (readable (by decide))
    engine.1.2.1 engine.2.1 (readable (by decide)) frameApart
    (separate (by decide) (by decide) (by decide))
    (by rw [thread]; exact readable (by decide))
    (by rw [thread]; exact separate (by decide) (by decide) (by decide))
    (by rw [guard]; decide) (by rw [guard]; decide) call.pc call.top call.receiver
    head (by decide) copy.header
  obtain ⟨out, req⟩ := pop.allocate code.1 code.2.1 space
  have link := call.link
  rw [call.top] at link
  exact ⟨out, req, req.head frameApart head, link, call.kept⟩

/-- The original mapped layout reaches the allocator with the
same stack and guard checks as the extended layout. -/
theorem HashRunAt.allocate
    (ok : Segment.ordered 0 (HashLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (run : HashRunAt (HashLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key v)
    (code : Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)) :
    ∃ out, AtRequest sig signature key v out ∧
      SliceAt out.mem (window 0 + 288) (window 2) 2 1003 ∧
      readLE v.mem (hashFrame + 400) 8 = btcdAMD64DispatchOpcodeBase + 2437 ∧
      Core.Heap.Preserved live old 296
        (HashLayout.memory i count sig (Script.payToPubKeyHashScript h)) v.mem := by
  exact run.allocateOn (Segment.readField (i := 6) ok rfl) (HashLayout.parser ok)
    (HashLayout.reload ok 24 rfl (text 31 rfl (by decide +kernel))) code

/-- The caller's original protected reads survive the depth write,
the nested return and all handler spills. -/
theorem AtRequest.keeps (req : AtRequest sig signature key v out)
    (before : Core.Heap.Preserved live old 296 m v.mem) :
    Core.Heap.Preserved live old 296 m out.mem := by
  have engine : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  intro x n held gap
  exact (req.keep (outside (by decide) (by decide) held gap)
    ((engine.apart held).storeField 296 8 (by decide))).trans (before x n held gap)

/-- Either surviving stack header still refers to the corresponding
payload in the selected unlocking script. -/
theorem AtRequest.item {j pos : Nat} {token : Script.Token}
    (req : AtRequest sig signature key v out)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (small : sig.length ≤ 10000)
    (before : Core.Heap.Preserved live old 296 m v.mem)
    (item : PushItem permissions v.mem (window 2) 0xc000 sig.length pos sig.length j token)
    (bound : j < 2) :
    PushItem permissions out.mem (window 2) 0xc000 sig.length pos sig.length j token := by
  have raw : (word sig.length).toNat = sig.length := by
    simp [word]
    omega
  have saved : ∀ off n : Nat, off + n ≤ 24 * (j + 1) →
      readLE out.mem (window 2 + word off) n = readLE v.mem (window 2 + word off) n := by
    intro off n fits
    have stack : DisjointRead hashFrame 448 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    exact req.keep (stack.field off n (by omega)) (depth.field off n (by omega))
  have extend := fun h => PushItem.keep (token := token) (pos := pos)
    (d := j) h src before (req.keeps before) saved
  rw [raw] at extend
  exact extend item

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
