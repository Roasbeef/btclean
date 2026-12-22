import BtcLean.Impl.ISA.RV64.ExecuteEncodingSave
import BtcLean.Impl.ISA.RV64.ExecuteEncodingSpills
import BtcLean.Impl.ISA.RV64.ExecuteEncodingLink

/-!
  # The linked RV64 signature encoding request

  Checked claims:
  * With flag bit 11 clear, a nonempty signature supplies its actual
    last byte and a prefix shorter by one to the encoding check.
  * The entire frame and the exact register arguments are exposed.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {method : UInt8}

/-- The parser's seven saved words include the shortened signature length. -/
def encodingWords (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  encodingSpills (encodingBegin m sp r) sp (put r 5 (r 14 + -1))

/-- All argument spills lie inside the measured frame. -/
theorem encodingWords_framed : Framed m (encodingWords m sp r) sp 144 :=
  fun _ _ gap => (encodingSpills_framed _ _ gap).trans (encodingBegin_framed _ _ gap)

/-- The actual call and its arguments, with a separate hash-type word. -/
structure EncodingCall (p : Permissions) (sp : Word) (method : UInt8) (s t : State) : Prop where
  /-- Execution starts at the actual byte parser. -/
  trace : CheckedTrace p s t
  /-- The next instruction belongs to the linked checkSignatureEncoding. -/
  pc : t.pc = btcdRV64CheckSignatureEncodingBase
  /-- The CHECKSIG parser receives the return. -/
  link : t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 222
  /-- The parser owns eighty bytes below its incoming stack pointer. -/
  stack : t.regs 2 = sp
  /-- The thread pointer is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The Engine is the first argument. -/
  engine : t.regs 10 = s.regs 16
  /-- The original pointer and capacity accompany the shortened length. -/
  slice : t.regs 11 = s.regs 13 ∧ t.regs 12 = s.regs 14 + -1 ∧ t.regs 13 = s.regs 15
  /-- The only write after saving the arguments is the hash type. -/
  memory : t.mem = storeLE 4 (encodingWords s.mem sp s.regs) (sp + 44)
    (method.toBitVec.zeroExtend 64)

/-- The signature-byte read and encoding call are reached with no
encoding validity precondition or restriction on the hash type. -/
theorem callEncodingWith {bits : Word} (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey s.mem)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : s.regs 2 = sp + 80) (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 80).toNat)
    (pc : s.pc = btcdRV64ParseBaseSigAndPubkeyBase)
    (inside : (s.regs 14 + -1).toNat < (s.regs 14).toNat)
    (access : DataAccess p.readable (s.regs 13 + (s.regs 14 + -1)) 1)
    (last : readLE s.mem (s.regs 13 + (s.regs 14 + -1)) 1 = method.toBitVec.zeroExtend 64)
    (gap : DisjointRead sp 144 (s.regs 13 + (s.regs 14 + -1)) 1)
    (engine : DataAccess p.readable (s.regs 16) 4)
    (flags : readLE s.mem (s.regs 16) 4 = bits)
    (clear : bits &&& 2048 = 0) (away : DisjointRead sp 144 (s.regs 16) 4) :
    ∃ t, EncodingCall p sp method s t := by
  obtain ⟨u, path, first, top, off, ⟨g, e, k, n, c, x, _, z⟩, saved⟩ :=
    encodingEnter (r := s.regs) mapped ex safe write aligned stack guard room inside
  rw [← pc] at path
  have before : Framed s.mem u.mem sp 144 := saved.symm ▸ encodingBegin_framed
  obtain ⟨v, steps, second, regs, mem⟩ :=
    encodingSpill (before.mapped safe mapped) ex safe write aligned top
  rw [← first] at steps
  have heap : v.mem = encodingWords s.mem sp s.regs := by
    rw [mem, saved]
    simp only [encodingWords, encodingSpills, e, off, z, x, n, c, k]
    rfl
  have frame : Framed s.mem v.mem sp 144 := heap.symm ▸ encodingWords_framed
  obtain ⟨t, trace, site, link, rsp, thread, vm, ptr, len, cap, endAt⟩ :=
    encodingLinkWith (r := v.regs) (method := method) (frame.mapped safe mapped) ex safe write
      aligned (by rw [regs, top]) (by rw [regs, x, off]; exact access)
      (by rw [regs, x, off, frame _ _ gap, last]) (by rw [regs, e]; exact engine)
      (by rw [regs, e, frame _ _ away, flags]) clear
  rw [← second] at trace
  rw [regs] at thread vm ptr len cap
  exact ⟨t, (path.trans steps).trans trace, site, link, rsp, thread.trans g, vm.trans e,
    ⟨ptr.trans x, len.trans off, cap.trans z⟩, heap ▸ endAt⟩

/-- With all flags clear the parser also reaches the encoding call. -/
theorem callEncoding (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey s.mem)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : s.regs 2 = sp + 80) (guard : DataAccess p.readable (s.regs 27 + 16) 8)
    (room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 80).toNat)
    (pc : s.pc = btcdRV64ParseBaseSigAndPubkeyBase)
    (inside : (s.regs 14 + -1).toNat < (s.regs 14).toNat)
    (access : DataAccess p.readable (s.regs 13 + (s.regs 14 + -1)) 1)
    (last : readLE s.mem (s.regs 13 + (s.regs 14 + -1)) 1 = method.toBitVec.zeroExtend 64)
    (gap : DisjointRead sp 144 (s.regs 13 + (s.regs 14 + -1)) 1)
    (engine : DataAccess p.readable (s.regs 16) 4)
    (flags : readLE s.mem (s.regs 16) 4 = 0) (away : DisjointRead sp 144 (s.regs 16) 4) :
    ∃ t, EncodingCall p sp method s t :=
  callEncodingWith mapped ex safe write aligned stack guard room pc inside access last gap engine
    flags rfl away

end BtcLean.Impl.ISA.RV64.Execute
