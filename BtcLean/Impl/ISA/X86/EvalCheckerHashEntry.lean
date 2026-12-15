import BtcLean.Impl.ISA.X86.EvalCheckerHashType
import BtcLean.Impl.ISA.Core.CheckerFields

/-!
  # Base SignatureHash entry from the copied signature on x86-64

  The last signature byte supplies the hash type. The linked call
  passes the script code, transaction, input index and amount address.
  The cache and version occupy the two words above the return link.

  Checked claims:
  * The checked path consumes the last byte and reaches SignatureHash.
  * A disjoint checker retains all fields, including the referenced
    amount, while the two argument words and link remain readable.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

variable {s t : State} {stop tx amount : Word} {i : Nat}

/-- The three pushed words affect no read beyond their 24-byte span. -/
theorem hashSaves_frame (m : Memory) (sp cache : Word) :
    Scan.Framed m (hashSaves m sp cache) (sp - 8 - 8 - 8) 24 := by
  intro a n gap
  have low : DisjointRead (sp - 8 - 8 - 8) 8 a n :=
    fun j hj => (by decide : 8 ≤ 24).trans (gap j hj)
  have mid := gap.storeField 8 8 (by decide)
  have high := gap.storeField 16 8 (by decide)
  rw [show sp - 8 - 8 - 8 + BitVec.ofNat 64 8 = sp - 8 - 8 from BitVec.sub_add_cancel _ _] at mid
  rw [show sp - 8 - 8 - 8 + BitVec.ofNat 64 16 = sp - 8 by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]] at high
  rw [hashSaves, low.read_store, mid.read_store, high.read_store]

/-- Only the eight bytes of the local signature end pointer change
when the checker removes the hash type. -/
theorem shortened_frame (m : Memory) (sp stop : Word) :
    Scan.Framed m (shortened m sp stop) (sp + 24) 8 := by
  intro a n away
  rw [shortened, away.read_store, away.read_store]

/-- The reached SignatureHash call includes the actual checker fields
and the hash type from the last byte of the signature copy. -/
structure AtHash (p : Permissions) (sp obj stop : Word) (s t : State) : Prop where
  /-- Both linked blocks execute on this path. -/
  path : CheckedTrace p s t
  /-- The next instruction belongs to SignatureHash. -/
  pc : t.pc = coreAMD64SignatureHashBase
  /-- The updated endpoint and three pushes account for all writes. -/
  mem : t.mem = hashSaves (shortened s.mem sp stop) sp (readLE s.mem (obj + 32) 8)
  /-- The link and stack arguments are at offsets zero, eight and sixteen. -/
  stack : t.regs 4 = sp - 8 - 8 - 8 ∧
    readLE t.mem (t.regs 4) 8 = coreAMD64CheckECDSASignatureBase + 393 ∧
    readLE t.mem (t.regs 4 + 8) 8 = 0 ∧
    readLE t.mem (t.regs 4 + 16) 8 = readLE s.mem (obj + 32) 8
  /-- The output and active script are passed in RDI and RSI. -/
  buffers : t.regs 7 = sp + 48 ∧ t.regs 6 = s.regs 14
  /-- The transaction and index are read from the original checker. -/
  selected : t.regs 2 = readLE s.mem (obj + 8) 8 ∧
    t.regs 1 = resize false (readLE s.mem (obj + 20) 4)
  /-- R8 holds the trailing byte and R9 points to the amount. -/
  args : t.regs 8 = (s.mem (stop - 1)).zeroExtend 64 ∧ t.regs 9 = obj + 24
  /-- The checker keeps the result, shortened signature and local key pointers. -/
  saved : t.fsBase = s.fsBase ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = obj ∧
    t.regs 12 = sp + 48 ∧ t.regs 13 = sp + 16 ∧ t.regs 14 = s.regs 14 ∧
    t.regs 15 = s.regs 15

/-- A nonempty signature copy in base mode reaches the linked hash
function with the original checker fields and the measured last byte. -/
theorem enterHash
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature s.mem)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (pc : s.pc = coreAMD64CheckECDSASignatureBase + 299)
    (top : s.regs 4 = sp) (bp : s.regs 5 = sp + 208)
    (checker : s.regs 3 = obj) (ver : s.regs 13 = 0)
    (last : s.regs 12 = stop) (ne : s.regs 7 ≠ stop)
    (read : UserSpan p.readable (stop - 1) 1)
    (away : DisjointRead (sp + 24) 8 (stop - 1) 1)
    (write : UserSpan p.writable (sp + 24) 8)
    (fields : UserSpan p.readable obj 40) (safe : DisjointRead (sp + 24) 8 obj 40)
    (w1 : UserSpan p.writable (sp - 8) 8) (w2 : UserSpan p.writable (sp - 8 - 8) 8)
    (w3 : UserSpan p.writable (sp - 8 - 8 - 8) 8) :
    ∃ t, AtHash p sp obj stop s t := by
  obtain ⟨_, a, path, next, tls, mem, typ, _, rsp, rbp, bx, baseMode, script, key⟩ :=
    hashType (f := s.flags) (fs := s.fsBase) code ex bp ver last ne read away write
  rw [← pc] at path
  have first : CheckedTrace p s a := path
  have frame : Scan.Framed s.mem a.mem (sp + 24) 8 := mem.symm ▸ shortened_frame _ _ _
  obtain ⟨_, t, call, site, seg, stores, stack, rbp', bx', out, active, transaction,
      index, hash, value, digest, vector, kept, copied⟩ :=
    hashCall (f := a.flags) (fs := a.fsBase) (Eval.preserve first code ex) ex
      (rsp.trans top) rbp (bx.trans checker) baseMode fields w1 w2 w3
  rw [← next] at call
  rw [frame (obj + 8) _ (safe.field 8 8 (by decide))] at transaction
  rw [frame (obj + 20) _ (safe.field 20 4 (by decide))] at index
  rw [frame (obj + 32) _ (safe.field 32 8 (by decide)), mem] at stores
  refine ⟨t, first.trans call, site, stores, ⟨stack, ?_⟩, ⟨out, active.trans script⟩,
    ⟨transaction, index⟩, ⟨hash.trans typ, value⟩, seg.trans tls, rbp', bx', digest, vector,
    kept.trans script, copied.trans key⟩
  rw [stack, stores]
  exact hashSaves_read _ _ _

/-- With a represented transaction checker and a 32-bit input index,
the callee receives that transaction and index, the selected amount
through R9, and a null cache. The checker remains represented. -/
theorem AtHash.fields (h : AtHash p sp obj stop s t)
    (data : CheckerFields s.mem obj tx i amount) (small : i < 2 ^ 32)
    (safe : DisjointRead (sp + 24) 8 obj 40)
    (apart : DisjointRead (sp - 8 - 8 - 8) 24 obj 40) :
    CheckerFields t.mem obj tx i amount ∧ t.regs 2 = tx ∧ t.regs 1 = word i ∧
      readLE t.mem (t.regs 9) 8 = amount ∧ readLE t.mem (t.regs 4 + 16) 8 = 0 := by
  have current : CheckerFields t.mem obj tx i amount := by
    rw [h.mem]
    exact (data.framed (shortened_frame _ _ _) safe).framed (hashSaves_frame _ _ _) apart
  refine ⟨current, h.selected.1.trans data.txPtr, ?_, ?_, h.stack.2.2.2.trans data.cache⟩
  · rw [h.selected.2, data.index]
    apply BitVec.eq_of_toNat_eq
    simp [word, resize]
    omega
  rw [h.args.2, current.amountValue]

end BtcLean.Impl.ISA.X86.Eval.Checker
