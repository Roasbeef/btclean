import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSafe

/-!
  # Runtime contracts for RV64 interpreter pushes

  Checked claims:
  * The loader and original GOT word suffice for every later dispatch.
  * Bulk copies protect all existing stack payloads and the current reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

open BtcLean.Impl.ISA.SpendImages
open StackCopy (beforeMove bothArrays)

/-- A full-stack insertion needs two allocation responses, an optional
copy and one release. A push with room uses a single allocation and an
optional copy, permitting two retired save slots. All requests
share the interpreter's responder. -/
def InsertHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn array buf : Word) (d count n : Nat) (s : State) : Prop :=
  let sp := s.regs 2
  let entry := base + -0x4b752
  if d = count then
    (1 < n → ∀ dest,
      Heap.Fresh (beforeMove live array d) p.readable p.writable 0 0 dest (48 * d) →
      Memmove.Runtime p (bothArrays live array dest d) fn response) ∧
    ∀ regs, CheckedTrace p s ⟨entry, regs, s.mem⟩ → Full.Called base s.regs regs array d →
      let call : State := ⟨entry, regs, s.mem⟩
      StackCopy.GrowRuntime p (beforeMove live array d) response entry (sp + -112) d call ∧
      StackCopy.GrowDataRuntime p live response entry (sp + -112) array d n call ∧
      StackCopy.GrowRelease p live response entry fn (sp + -112) array buf d n call
  else
    SpareNew p live response base sp array count n s ∧
    (1 < n → Memmove.Runtime p (withBuffer (during live sp) array (24 * count)) fn response)

/-- The live import slot still names the original library before a
multibyte insertion, including when the stack was inherited. -/
theorem Position.resolved
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (member : token ∈ Script.Token.readAll program) (many : 1 < token.data.length) :
    Memmove.Resolved p bias fn s.mem ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 := by
  obtain ⟨⟨image, exec, access, value, aligned⟩, code, slot, low, safe, away⟩ :=
    setup.loader token member many
  have same := (h.frame.prior _ _ slot low safe.1 away).trans (pending_read _ safe.2)
  exact ⟨⟨h.images image exec code, exec, access, same.trans value, aligned⟩, code, slot, low⟩

/-- The same copy target remains resolved after any number of pushes. -/
theorem Current.resolved
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s)
    (member : token ∈ Script.Token.readAll program) (many : 1 < token.data.length) :
    Memmove.Resolved p bias fn s.mem ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 :=
  h.position.resolved setup.context member many

/-- A full array needs the same allocation and copy responses at
every opcode position. -/
theorem Position.fullHeap
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400)
    (member : token ∈ Script.Token.readAll program)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length items.length token.data.length s) :
    Full.Runtime p (retain live items buf cap) response bias fn array buf items.length
      token.data.length s.regs s.mem := by
  obtain ⟨site, rs, mem⟩ := s
  dsimp only at pc
  subst site
  rw [InsertHeap, ite_eq_left rfl] at runtime
  refine ⟨?_, runtime.2⟩
  intro many
  obtain ⟨target, code, slot, low⟩ := h.resolved setup member many
  have top := h.regs.1.1
  dsimp only at top ⊢
  rw [top]
  exact ⟨target, retainedSpan code, writableApart setup.copy.copy.write target.2.1.2,
    retainedSpan slot, low, runtime.1 many⟩

/-- The full-stack helper's bulk interface follows from the reached
response contract and the original resolved import. -/
theorem Current.fullHeap
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400)
    (member : token ∈ Script.Token.readAll program)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length items.length token.data.length s) :
    Full.Runtime p (retain live items buf cap) response bias fn array buf items.length
      token.data.length s.regs s.mem :=
  h.position.fullHeap setup.context pc member runtime

/-- A spare slot needs the same payload allocation and library
contract independently of the initial depth. -/
theorem Position.spareHeap
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (room : items.length < count)
    (member : token ∈ Script.Token.readAll program)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length count token.data.length s) :
    SpareNew p (retain live items buf cap) response
      (bias + coreRV64EvalScriptBase) sp array count token.data.length s ∧
    Spare.Library p (during (retain live items buf cap) sp)
      response bias fn array count token.data.length s.mem := by
  rw [InsertHeap, ite_eq_right room.ne, h.regs.1.1] at runtime
  refine ⟨runtime.1, ?_⟩
  intro many
  obtain ⟨target, code, slot, low⟩ := h.resolved setup member many
  have away := writableApart setup.copy.copy.write target.2.1.2
  exact ⟨target, duringSpan (retainedSpan code) away, duringSpan (retainedSpan slot) low,
    runtime.2 many⟩

/-- A spare slot removes both array allocation and release from the
runtime obligations. Only the payload copy may use the library. -/
theorem Current.spareHeap
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s)
    (room : items.length < count)
    (member : token ∈ Script.Token.readAll program)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length count token.data.length s) :
    SpareNew p (retain live items buf cap) response
      (bias + coreRV64EvalScriptBase) sp array count token.data.length s ∧
    Spare.Library p (during (retain live items buf cap) sp)
      response bias fn array count token.data.length s.mem :=
  h.position.spareHeap setup.context room member runtime

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
