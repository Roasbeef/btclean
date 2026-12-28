import BtcLean.Impl.ISA.RV64.Chain.Model.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # A simple hash library on x86-64

  The function gets a closure that writes a message. It looks at the address of the
  closure's code, reads the message from memory and writes its hash.

  Checked claims:
  * `header_eq`: a header in memory has the value that the function reads.
  * `leads_putText` and `leads_putHash`: a function that writes a text or the hash
    of a message leads to it.
  * `hashLibrary`: the simple library meets the contracts of the hash
    functions.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (bytesAt fourAt hashAt headerAt txAt)
open BtcLean.Impl.ISA.RV64.Go (Given Text epoch)
open BtcLean.Impl.ISA.Symbolic
open Go Wide
open BtcLean.Serialize (Codec)

/-- A function that writes a text behind its return address. -/
def putText (text : State → List UInt8) (s : State) : State :=
  back s s.regs fun x => ((text s)[
    (x - (s.regs 4 + 8#64)).toNat]?.map UInt8.toBitVec).getD (s.mem x)

/-- A function that writes the hash of a message behind its return address. -/
def putHash (message : State → List UInt8) : State → State :=
  putText fun s => Sha256.sha256d (message s)

/-- The message that the closure at `c` writes. The first word has the address of its
code. All closures that are not listed write the block header that they know. -/
noncomputable def messageAt (m : Memory) (c : Word) : List UInt8 :=
  let code := readLE m c 8
  let p := readLE m (c + 8#64) 8
  if code = 0x7b9b20#64 then bytesAt m p 64
  else if code = 0x77dc80#64 then bytesAt m p (readLE m (c + 16#64) 8).toNat
  else if code = 0x7748c0#64 then Codec.encode (txAt m p).body
  else if code = 0x77dc20#64 then
    bytesAt m (readLE m (p + 40#64) 8) (readLE m (p + 48#64) 8).toNat
  else if code = 0x774860#64 then Codec.encode (txAt m p)
  else Codec.encode (headerAt m p)

/-- `DoubleHashRaw` writes the hash of the message of the closure at RAX. -/
noncomputable def doubleHash : State → State := putHash fun s => messageAt s.mem (s.regs 0)

variable {serve : Word → State → State} {pc fs : Word} {r : Nat → Word} {f : Flags} {m : Memory}
  {S : Given} {k depth : Nat} {l : List (Word × Nat)} {message : State → List UInt8}
  {bytes : List UInt8} {G : Program} {a : Word} {h : BlockHeader}

private theorem hash_eq {hash : Hash256} (text : Text G.base S a hash.bytes)
    (still : Still S.I S.start m) : hashAt m a = hash := by
  have size : hash.bytes.length = 32 := hash.length_val
  apply Subtype.ext
  refine List.ext_getElem (by simp [hash.length_val]) fun i lt lt' => ?_
  have lt'' : i < hash.bytes.length := lt'
  simp only [hashAt, List.getElem_map, List.getElem_range]
  rw [still _ (text.own _ (hits_offset lt'')), text.value i lt'']

private theorem four_eq {v : UInt32} {o : Word} (own : Within S.I (a, 104))
    (part : Part (o, 4) (a, 104)) (value : readLE S.start o 4 = BitVec.ofNat 64 v.toNat)
    (still : Still S.I S.start m) : fourAt m o = v := by
  have := v.toNat_lt
  rw [fourAt, read_still still own part, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact UInt32.ofNat_toNat

/-- A header in memory has the value that the function reads. -/
theorem header_eq (at_ : HeaderAt G S a h) (still : Still S.I S.start m) : headerAt m a = h := by
  have own := at_.own
  have small : h.time.toNat + epoch < 2 ^ 64 := by
    have := h.time.toNat_lt
    unfold epoch
    omega
  have seconds : readLE m (a + 80#64) 8 = BitVec.ofNat 64 (h.time.toNat + epoch) :=
    (read_still still own (by region)).trans at_.time
  rw [headerAt, four_eq own (by region) at_.version still, hash_eq at_.previous still,
    hash_eq at_.root still, seconds, four_eq own (by region) at_.bits still,
    four_eq own (by region) at_.nonce still, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.add_sub_cancel, UInt32.ofNat_toNat]

/-- A function that writes a text. -/
theorem leads_putText (at_ : serve pc = putText message)
    (ready : Ready (program serve) S r m [(r 4 + 8#64, k)] l depth 0x10000)
    (room : bytes.length ≤ k) (small : bytes.length < 2 ^ 64)
    (eq : message ⟨pc, r, f, m, fs⟩ = bytes) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ [(r 4 + 8#64, k)] 0x10000 fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) bytes) := by
  refine leads_back at_ rfl ready ((grows_stores (serve := serve) (S := S)
    (w := [(r 4 + 8#64, k)]) (fun x off => ?_) ready.able fun _ mem => mem).le (Nat.zero_le _))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ fun i lt => ?_
  · have far : k ≤ (x - (r 4 + 8#64)).toNat := by
      by_contra! near
      exact outside_iff.mp off _ (.head _) near
    simp only [eq]
    rw [List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none]
  · have at_ : r 4 + 8#64 + BitVec.ofNat 64 i - (r 4 + 8#64) = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm (r 4 + 8#64), BitVec.add_sub_cancel]
    simp only [eq, at_]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getElem?_eq_getElem lt,
      Option.map_some, Option.getD_some]

/-- A function that writes a hash. -/
theorem leads_putHash (at_ : serve pc = putHash message)
    (ready : Ready (program serve) S r m [(r 4 + 8#64, k)] l depth 0x10000) (room : 32 ≤ k)
    (eq : message ⟨pc, r, f, m, fs⟩ = bytes) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ [(r 4 + 8#64, k)] 0x10000 fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) (Sha256.sha256d bytes)) :=
  leads_putText at_ ready ((Sha256.sha256d_length bytes).trans_le room)
    ((Sha256.sha256d_length bytes).trans_lt (by decide)) (congrArg Sha256.sha256d eq)

/-- The simple library meets the contracts of the hash functions. -/
theorem hashLibrary (at_ : serve 0x753d60#64 = doubleHash) :
    HashLibrary (program serve) where
  headerHash S r f m fs h ready _ code head := by
    refine leads_putHash at_ ready (by decide) ?_
    have eq := header_eq head ready.world.still
    dsimp only [messageAt]
    simp only [headerWriters, List.mem_cons, List.not_mem_nil, or_false] at code
    rcases code with code | code | code | code | code | code <;>
      simp only [code, eq, BitVec.reduceEq, ↓reduceIte]

end BtcLean.Impl.ISA.X86.Chain.Model
