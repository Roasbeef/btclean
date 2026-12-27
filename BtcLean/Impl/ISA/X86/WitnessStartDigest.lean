import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.HashCalls
import BtcLean.Impl.ISA.X86.WitnessStartHash

/-!
  # The hash of the witness script on x86-64

  Checked claims:
  * `sum_call`: crypto/sha256.Sum256 puts the digest of a slice of any size in the
    argument slots of its caller.
  * `matched`: the function compares the digest with the program.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout}
  {sp g ret link vm main wit cap src data room : Word} {depth e turn cost count : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {s u : State} {v : Setup}
  {bytes program : List UInt8} {post : State → Prop}

/-- A routine hashes a slice with SHA-256. -/
theorem sum_call (sha : ShaCalls p lib H e turn)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64Sha256Base ret sp g m u)
    (text : Linked p I start (btcdAMD64Sha256Base, btcdAMD64Sha256)) (deep : 8 + e ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (at0 : u.regs 0 = src) (at3 : u.regs 3 = word bytes.length)
    (size : bytes.length ≤ (u.regs 1).toNat ∧ (u.regs 1).toNat < 2 ^ 63)
    (short : bytes.length < 2 ^ 61)
    (source : Source p H ⟨sp, depth, L.top⟩ m src bytes.length) (stored : Stored src bytes m)
    (avoid : Avoid l [(0, 56)] L.top) (fits : 56 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      Stored sp (Sha256.sha256 bytes) t.mem → Served p lib post t) : Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : 64 ≤ 8 + L.top := by unfold Layout.top; omega
  refine (sha.single I start bytes u (at_.enter h.frame text deep slots canonical) short at3 size
    (h.passes at_ deep slots source) (by
      rw [at3]
      exact ShaReply.reads rfl (by omega) (h.bytes at_ some' source stored))).run
    fun t ⟨back, digest, effect⟩ => next t (at_.back back)
      (h.called at_ some' effect avoid fits) ?_
  rw [at_.up] at digest
  intro i lt
  have wide := Sha256.sha256_length bytes
  rw [slice_byte digest (by omega)]

/-- From the return of Sum256 to the answer of the comparison with the program. -/
theorem matched {digest : List UInt8} (compares : Compares p lib H)
    (equal : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual))
    (body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody))
    (h : Kept p H layout sp g depth I start s.mem
      (scripted data room bytes.length (spilled vm wit cap link count)) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 659) sp g s) (size : v.size = 32)
    (wide : digest.length = 32) (long : program.length = 32) (held : Stored sp digest s.mem)
    (place : Source p H ⟨sp, depth, layout.top⟩ s.mem v.data 32)
    (stored : Stored v.data program s.mem) :
    Served p lib (fun t => Runs (here + word 746) sp g t ∧
      Kept p H layout sp g depth I start s.mem
        (scripted data room bytes.length (spilled vm wit cap link count)) 0 t.mem ∧
      (t.regs 0).truncate 8 = if digest = program then 1 else 0) s := by
  refine .block (copies_digest h code user run) fun t ⟨run, k, copy, t0⟩ => ?_
  refine .block (asks_compare k (E.kept k) code user deep run t0 size)
    fun u ⟨at_, u0, u3, u1⟩ => ?_
  have inner : 8 + 0 ≤ depth := deep
  have frame : UserSpan p.readable (sp + word 106) 32 := k.get user 106 32 (by decide)
  have hidden := at_.hidden k.frame deep
  have slot := k.frame.slot (off := 106) (k := 32) (show 106 + 32 ≤ layout.top by decide)
  have same : ∀ i, i < 32 → u.mem (sp + word 106 + word i) = t.mem (sp + word 106 + word i) :=
    fun i lt => hidden.kept _ (slot.2 i lt) nofun
  refine (compares I start u digest program (at_.enter k.frame equal inner (by decide) (by decide))
    body (by rw [u1, wide]; decide) (long.trans wide.symm) (by
      rw [u0, wide]
      exact frame.mono fun _ s => s.2)
    (by rw [u3, long]; exact place.1) (by
      rw [u0]
      exact fun i lt => (same i (by omega)).trans ((copy i (by omega)).trans (held i lt))) (by
      rw [u3]
      exact k.bytes at_ deep (by rw [long]; exact k.source place) fun i lt =>
        (k.same place i (by omega)).trans (stored i lt))).run
    fun w ⟨back, mem, answer⟩ => .done ⟨at_.back back, ?_, answer⟩
  rw [mem]
  exact k.entered at_ deep

end BtcLean.Impl.ISA.X86.WitnessStart
