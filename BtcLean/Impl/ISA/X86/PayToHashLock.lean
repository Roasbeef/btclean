import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.X86.PayToHashPushes
import BtcLean.Impl.ISA.X86.PayToHashSelect

/-!
  # The locking script of a P2SH spend on x86-64

  Checked claims:
  * Each opcode of these scripts takes the loop to the place behind it, and what
    the spend relies on stays in place.
  * The locking script replaces the redeem script on the stack by the comparison
    of its hash.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

set_option maxRecDepth 32768

open BtcLean.Script (Token)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (payToScriptHashScript)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Execute

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {k : Site}
  {c : Cursor} {t : State} {v : View} {first : Memory} {cost d fee : Nat}
  {xs old : List (List UInt8)} {top one two digest : List UInt8} {data cap : Word}

/-- The code, the library and the caller during a spend. -/
structure Runtime (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (first : Memory) (k : Site) (d fee : Nat) : Prop where
  /-- The code and the tables. -/
  image : Image p I first
  /-- The library routines. -/
  calls : Calls p lib H d fee
  /-- They keep the segment base. -/
  steady : Steady lib
  /-- The stack limit of the goroutine is an input. -/
  guard : Span I (k.g + 16) 8
  /-- The caller has a user address. -/
  canonical : k.ra.toNat < 2 ^ 47
  /-- The stack is deep enough. -/
  deep : 512 + d ≤ k.depth

/-- OP_HASH160 replaces the top item by its hash. -/
theorem Here.hash (h : Here p H I first k c (xs ++ [top]) old v cost t)
    (r : Runtime p lib H I first k d fee) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 1000) (op : c.bytes[c.pos]? = some 169)
    (heap : cost + (H.charge 20 + fee) ≤ H.room first) :
    Served p lib (Gone p H I first k
      { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
      (xs ++ [Hash160.hash160 top]) old v (cost + (H.charge 20 + fee))) t := by
  obtain ⟨J, ready, s⟩ := h
  have deep := r.deep
  have room := s.moved.grown.room
  exact (hash_step ready s.on r.calls r.steady (s.moved.image ready.world r.guard r.image)
    (by omega) bound charge few (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans op))
    (by omega)).mono fun _ went => s.went went ⟨rfl, rfl, rfl, rfl⟩

/-- OP_EQUAL compares the two top items. -/
theorem Here.equal (h : Here p H I first k c (xs ++ [one, two]) old v cost t)
    (r : Runtime p lib H I first k d fee) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]? = some 135)
    (heap : cost + H.charge 1 ≤ H.room first) :
    Served p lib (Gone p H I first k
      { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
      (xs ++ [Bool.item (two == one)]) old v (cost + H.charge 1)) t := by
  obtain ⟨J, ready, s⟩ := h
  have deep := r.deep
  have room := s.moved.grown.room
  exact (equal_step ready s.on r.calls r.steady (s.moved.image ready.world r.guard r.image)
    (by omega) bound charge few (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans op))
    (by omega)).mono fun _ went => s.went went ⟨rfl, rfl, rfl, rfl⟩

/-- A data push. -/
theorem Here.push {token : Token} {rest : List UInt8}
    (h : Here p H I first k c xs old v cost t) (few : xs.length < 1003)
    (bound : c.bytes.length ≤ 10000)
    (read : ∃ lt : c.pos < c.bytes.length,
      Token.read c.bytes[c.pos] (c.bytes.drop (c.pos + 1)) = some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p t (Gone p H I first k
      { c with pos := c.pos + token.byteSize, items := xs.length + 1 } (xs ++ [token.data]) old v
      cost) := by
  obtain ⟨J, ready, s⟩ := h
  exact arrives_mono (push_step ready s.on few bound read.choose_spec push limit s.text)
    fun _ went => by simpa using s.went went ⟨rfl, rfl, rfl, rfl⟩

/-- OP_DUP copies the top item. -/
theorem Here.dup (h : Here p H I first k c (xs ++ [top]) old v cost t)
    (r : Runtime p lib H I first k d fee)
    (helper : Linked p I first (btcdAMD64DupNBase, btcdAMD64DupN))
    (bound : c.bytes.length ≤ 10000) (charge : c.count < 201) (few : xs.length < 1000)
    (op : c.bytes[c.pos]? = some 118) :
    CheckedArrives p t (Gone p H I first k
      { c with pos := c.pos + 1, items := xs.length + 2, count := c.count + 1 }
      (xs ++ [top, top]) old v cost) := by
  obtain ⟨J, ready, s⟩ := h
  have frame := back ready.world.frame r.guard s.moved.more s.moved.same
  exact arrives_mono (dup_step ready s.on
      ⟨helper.1, helper.2.1.mono s.moved.more, helper.now frame⟩ few bound charge
      (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans op)))
    fun _ went => by simpa using s.went went ⟨rfl, rfl, rfl, rfl⟩

/-- OP_EQUALVERIFY goes on if the two top items are equal. Otherwise Execute
returns the error. -/
theorem Here.verify (h : Here p H I first k c (xs ++ [one, two]) old v cost t)
    (r : Runtime p lib H I first k d fee) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]? = some 136)
    (heap : cost + (H.charge 1 + errorCost H 21) ≤ H.room first) :
    Served p lib (fun u => if two == one then Gone p H I first k
        { c with pos := c.pos + 1, items := xs.length, count := c.count + 1 } xs old v
          (cost + (H.charge 1 + errorCost H 21)) u
      else Final k false u) t := by
  obtain ⟨J, ready, s⟩ := h
  have deep := r.deep
  have room := s.moved.grown.room
  refine (verify_step ready s.on r.calls r.steady (s.moved.image ready.world r.guard r.image)
    r.deep bound charge few (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans op))
    r.canonical (by omega)).mono fun _ went => ?_
  split at went
  · rename_i same
    rw [ite_eq_left same]
    exact s.went went ⟨rfl, rfl, rfl, rfl⟩
  · rename_i other
    rwa [ite_eq_right other]

/-- The locking script leaves the comparison of the hash on the stack. -/
theorem lock_run (h : Here p H I first k
      ⟨data, cap, 1, payToScriptHashScript digest, 0, xs.length + 1, 0, 0⟩ (xs ++ [top]) old v cost
      t) (r : Runtime p lib H I first k d fee) (size : digest.length = 20)
    (few : xs.length < 999) (heap : cost + (H.charge 20 + fee) + H.charge 1 ≤ H.room first) :
    Served p lib (fun u => Gone p H I first k
      ⟨data, cap, 1, payToScriptHashScript digest, 23, xs.length + 1, 2, 2⟩
      (xs ++ [Bool.item (Hash160.hash160 top == digest)]) old v
      (cost + (H.charge 20 + fee) + H.charge 1) u) t := by
  have length : (payToScriptHashScript digest).length = 23 := by
    simp [payToScriptHashScript, size]
  have read := Token.read_pushEncoding (data := digest) (by omega) [0x87]
  rw [size] at read
  have last : (payToScriptHashScript digest)[22]? = some 135 := by
    simp [payToScriptHashScript, size]
  have parse3 : Spend.Parses ((payToScriptHashScript digest).drop 22) := by
    have : (payToScriptHashScript digest).drop 22 = [0x87] := by
      simp [payToScriptHashScript, size]
    rw [this]
    exact (Spend.parses_cons _ _).mpr ⟨⟨135, []⟩, [], rfl, Spend.parses_nil⟩
  have parse2 : Spend.Parses ((payToScriptHashScript digest).drop 1) :=
    (Spend.parses_cons _ _).mpr ⟨_, _, read,
      (Spend.parses_cons _ _).mpr ⟨⟨135, []⟩, [], rfl, Spend.parses_nil⟩⟩
  refine (h.hash r (by simp [length]) (by simp) (by omega) rfl (by omega)).bind fun u g => ?_
  change Served p lib _ u
  refine .block (g.next (by simp) (by simp; omega) (by simp [length]) (by simp [length]) parse2)
    fun u h => ?_
  refine .block (h.push (token := ⟨20, digest⟩) (rest := [0x87]) (by simp; omega)
    (by simp [length]) ⟨by simp [length], read⟩ (.inl (by change 1 ≤ 20 ∧ 20 ≤ 78; decide))
    (by simp [size])) fun u g => ?_
  have pos : 0 + 1 + (⟨20, digest⟩ : Token).byteSize = 22 := by
    simp [Token.byteSize, Token.lengthFieldSize, size]
  simp only [pos] at g
  refine .block (g.next (by simp) (by simp; omega) (by simp [length]) (by simp [length]) parse3)
    fun u h => ?_
  rw [List.append_assoc] at h
  refine (h.equal r (by simp [length]) (by simp) (by omega) last (by omega)).mono fun u g => ?_
  have flip : (digest == Hash160.hash160 top) = (Hash160.hash160 top == digest) :=
    Bool.beq_comm
  rw [flip] at g
  exact g

end BtcLean.Impl.ISA.X86.PayToHash
