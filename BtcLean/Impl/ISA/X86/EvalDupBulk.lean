import BtcLean.Impl.ISA.X86.EvalDupTemporary

/-!
  # The resolved OP_DUP copy on x86-64

  For a source longer than one byte the handler calls the linked
  import stub. The external response supplies the copied bytes and
  the register used to reload the full stack bounds.

  Checked claims:
  * The exact linked request reaches the resolved memmove address.
  * Its framed response copies every byte and the caller resumes
    with the old stack end and capacity.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

/-- The moved payload fills the allocation. Only the return
link can change among the protected bytes. -/
def Copied (live : Word → Prop) (sp ptr buf : Word) (n : Nat) (m out : Memory) : Prop :=
  Heap.Preserved live (sp - 8) 8 m out ∧
    ∀ i, i < n → out (ptr + word i) = m (buf + word i)

/-- The one-byte case uses a checked trace without an external
move. Longer inputs reach the actual import and its return site. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp old buf ptr : Word) (n : Nat) (s t : State) (count : Nat := 1) : Prop :=
  if n = 1 then CheckedTrace p s t else
    ∃ back, Memmove.Via p (protectedAt live sp old count) response fn (site bias + 157)
      (sp - 8) buf ptr n s back ∧ CheckedTrace p back t

private theorem stub (bias : Word) :
    site bias + -8195520 = bias + coreAMD64MemmovePLTBase := by
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- The checked CALL and pinned import jump precede the runtime
response. The reload uses the same header as before allocation. -/
theorem bulk (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (code : Mapped (site bias) handler heap)
    (kept : Before live sp old m heap count) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (reg : r 1 = ptr) (src : r 6 = buf) (size : r 0 = word bytes.length)
    (alloc : DataAllocation (protectedAt live sp old count) p ptr bytes.length)
    (many : 1 < bytes.length) (loaded : Memmove.Resolved p bias fn heap)
    (safe : DisjointRead (sp - 8) 8 (bias + coreAMD64MemmoveSlot) 8)
    (runtime : Memmove.Runtime p (protectedAt live sp old count) fn response) :
    ∃ t, ViaCopy p live response bias fn sp old buf ptr bytes.length
        ⟨site bias + 143, r, f, heap, fs⟩ t count ∧
      Ready (site bias) sp fs (r 12) ptr (lastSlot old count) bytes.length t ∧
      Copied (protectedAt live sp old count) sp ptr buf bytes.length heap t.mem := by
  have lowPC : (site bias + -8195520).toNat < 2 ^ 47 := by
    rw [stub]
    have first := (loaded.2.1.2 0 (by decide +kernel)).1
    rwa [show BitVec.ofNat 64 0 = 0 from rfl, addZero] at first
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, path, siteAt, tls, rsp, dst, arg, len, saved, obj,
      length, state⟩ :=
    call (f := f) (fs := fs) code top bp reg src size env.link.2.1 lowPC env.code.2.1
  dsimp only at siteAt tls rsp dst arg len saved obj length state
  rw [stub] at siteAt
  subst pc seg mem
  have link : readLE (storeLE 8 heap (sp - 8) (site bias + 157)) (sp - 8) 8 = site bias + 157 :=
    Scan.read_eight ..
  have valid : (site bias + 157).toNat < 2 ^ 47 :=
    (env.code.2.1.2 157 (by decide +kernel)).1
  have loader : Memmove.Resolved p bias fn (storeLE 8 heap (sp - 8) (site bias + 157)) :=
    ⟨Eval.mapStore loaded.1 loaded.2.1 env.link.2.1, loaded.2.1, loaded.2.2.1,
      (safe.read_store _ _).trans loaded.2.2.2.1, loaded.2.2.2.2⟩
  have source := env.payload
  obtain ⟨⟨back, rt, ff, out, thread⟩, via, moved⟩ :=
    Memmove.invoke (r := rs) (f := flags) (fs := fs) loader runtime
      (by rw [rsp]; exact env.link.2.2.2) (by rw [rsp]; exact env.link.1)
      (by rw [rsp]; exact env.link.2.2.1) (by rw [rsp, link]; exact valid) len
      many env.size.2 (by rw [arg]; exact source.1)
      (by rw [arg]; exact env.protect source.2.1 source.2.2.1)
      (by rw [dst]; exact alloc.2.1) (by rw [dst]; exact alloc.1.2.2)
  obtain ⟨⟨ret, stackAt, segment, keepRegs, keep⟩, value, copied⟩ := moved
  dsimp only at ret stackAt segment keepRegs keep value copied
  rw [rsp, link] at ret
  rw [rsp, BitVec.sub_add_cancel] at stackAt
  rw [dst] at value
  subst back thread
  have image := keep.mapped env.code.2.2 (preserve path code env.code.2.1)
  have spill : Scan.Framed heap (storeLE 8 heap (sp - 8) (site bias + 157)) (sp - 8) 8 :=
    fun _ _ sep => sep.read_store ..
  have stable := (Heap.of_framed spill).respond keep
  have before : Before live sp old m out count :=
    fun a k span free gap => (stable a k span free).trans (kept a k span free gap)
  obtain ⟨stackArg, head⟩ := env.stackAt before
  obtain ⟨_, t, run, ready, same⟩ :=
    reload (f := ff) (fs := fs) image stackAt ((keepRegs 5 (by decide)).trans saved)
      value ((keepRegs 14 (by decide)).trans length) env.frame.1 stackArg
      env.caller.output.2.1 head env.code.2.1
  rw [keepRegs 12 (by decide), obj] at ready
  refine ⟨t, ?_, ready, same.symm ▸ stable, ?_⟩
  · rw [ViaCopy, ite_eq_right (by omega)]
    rw [rsp, link, arg, dst] at via
    exact ⟨_, via.prepend path, run⟩
  intro i hi
  rw [same]
  rw [arg, dst] at copied
  exact (copied i hi).trans (spill.byte (linkGap env.caller.depth source.2.2.1) hi)

end BtcLean.Impl.ISA.X86.Eval.Dup
