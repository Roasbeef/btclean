import BtcLean.Impl.ISA.X86.PayToHashOpen

/-!
  # A P2SH spend in btcd's Execute on x86-64

  Checked claims:
  * Execute runs the unlocking script and the locking script and starts the
    redeem script, for every answer of the hash comparison.
  * For `<key> OP_CHECKSIG` and for a key-hash script it returns nil exactly when
    the signature check of the Script rule succeeds.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

set_option maxRecDepth 32768

open BtcLean.Script (SpendContext Token payToPubKeyHashScript)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (KeyScript PushSequence checkSigAnswer keyHashAnswer passes)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.PayToHash.Tail (switchCost)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {k : Site} {t : State}
  {v : View} {m : Memory} {d fee d' fee' shaFee checkFee askFee budget : Nat}
  {sdata scap data cap : Word} {bytes digest inner : List UInt8} {front prior : List Token}
  {redeem sig pub push : Token} {flags : Script.Flags} {ctx : SpendContext} {answer : Bool}

/-- What the first two scripts take from the heap when the unlocking script
pushes `n` items. -/
def reached (H : GoHeap) (fee n : Nat) : Nat :=
  0 + (H.charge 24 + H.charge (24 * n)) + (H.charge 20 + fee) + H.charge 1 + switchCost H

/-- Execute runs the first two scripts. It goes on with the redeem script if the
hash is right, and it returns the error for a false item otherwise. -/
theorem Opened.through (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (seq : PushSequence bytes (front ++ [redeem])) (some' : 0 < front.length)
    (few : front.length < 999) (valid : Spend.Parses redeem.data)
    (heap : reached H fee (front.length + 1) ≤ H.room m)
    (rest : ∀ u data cap list saved,
      Here p H I m k ⟨data, cap, 2, redeem.data, 0, front.length, 0, 0⟩ (front.map Token.data)
        (front.map Token.data ++ [redeem.data])
        { v with list := list, limit := 4, separator := 0, saved := saved }
        (reached H fee (front.length + 1)) u → Served p lib (Final k answer) u)
    (entry : Called k t) (mem : t.mem = m) :
    Served p lib (Final k (decide (Hash160.hash160 redeem.data = digest) && answer)) t := by
  have r := h.runtime
  have deep := r.deep
  have short := h.short
  have bounds := seq.bounds redeem (by simp)
  have length : (Spend.payToScriptHashScript digest).length = 23 := by
    simp [Spend.payToScriptHashScript, h.size]
  unfold reached at heap rest
  refine .block (h.run entry mem) fun u at0 => ?_
  refine .block (pushes at0 seq (by simp; omega) h.short) fun u ⟨ordinal, at1⟩ => ?_
  have items : ([] : List (List UInt8)) ++ (front ++ [redeem]).map Token.data =
      front.map Token.data ++ [redeem.data] := by simp
  rw [items] at at1
  have count : (front.map Token.data ++ [redeem.data]).length = front.length + 1 := by simp
  refine (first_change at1 r.image r.calls r.steady r.guard (by omega) rfl rfl
    (by dsimp only; omega) (by omega) h.list h.second h.locking h.texts.2 (by omega)
    (by rw [count]; omega)).bind
    fun u ⟨copy, at2⟩ => ?_
  change Served p lib _ u
  have pushed : (front.map Token.data).length = front.length := List.length_map _
  rw [List.length_append, List.length_singleton, pushed] at at2
  refine (lock_run (by rw [pushed]; exact at2) r h.size (by omega) (by omega)).bind
    fun u at3 => ?_
  change Served p lib _ u
  refine (second_change at3 r.image r.calls r.steady r.guard (by omega) r.canonical rfl length.symm
    (by dsimp only; omega) (by omega) h.limit h.clean (by rw [pushed]) h.list
    ⟨bounds.1, by omega⟩ valid (by omega)).bind fun u post => ?_
  change Served p lib _ u
  rcases post with ⟨no, final⟩ | ⟨yes, data, cap, list, at4⟩
  · rw [beq_eq_false_iff_ne] at no
    rw [decide_eq_false no]
    exact .done final
  · rw [beq_iff_eq] at yes
    rw [decide_eq_true yes, Bool.true_and]
    rw [pushed] at at4
    exact rest _ _ _ _ _ at4

/-- P2SH around `<key> OP_CHECKSIG`. -/
theorem Opened.key (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (seq : PushSequence bytes (prior ++ [sig, redeem])) (few : prior.length < 998)
    (lock : KeyScript redeem.data push)
    (s : Signer p lib H I m k v flags ctx redeem.data sig.data d' fee' shaFee checkFee askFee
      budget)
    (heap : reached H fee (prior.length + 2) + budget + H.charge 24 + H.charge 24 ≤ H.room m)
    (entry : Called k t) (mem : t.mem = m) :
    Served p lib (Final k (decide (Hash160.hash160 redeem.data = digest) &&
      passes (checkSigAnswer flags ctx .base redeem.data sig.data push.data))) t := by
  have size : (prior ++ [sig]).length = prior.length + 1 := by simp
  have long := seq.bounds redeem (by simp)
  have short := seq.bounds sig (by simp)
  have eq : prior ++ [sig, redeem] = (prior ++ [sig]) ++ [redeem] := by simp
  rw [eq] at seq
  refine h.through seq (by omega) (by omega) lock.1
    (by rw [size]; change reached H fee (prior.length + 2) ≤ _; omega)
    (fun u data cap list saved at_ => ?_) entry mem
  rw [size] at at_
  have items : (prior ++ [sig]).map Token.data = prior.map Token.data ++ [sig.data] := by simp
  rw [items] at at_
  exact key_run (v := { v with list := list, limit := 4, separator := 0, saved := saved })
    (by rw [List.length_map]; exact at_) h.runtime lock s ⟨rfl, rfl, rfl⟩ rfl h.clean
    (by omega) (by rw [List.length_map]; exact few) short.2 heap

/-- P2SH around a key-hash script. -/
theorem Opened.keyHash (h : Opened p lib H I m k v d fee sdata scap data cap bytes digest)
    (seq : PushSequence bytes (prior ++ [sig, pub, redeem])) (few : prior.length < 996)
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20)
    (helper : Linked p I m (btcdAMD64DupNBase, btcdAMD64DupN))
    (s : Signer p lib H I m k v flags ctx redeem.data sig.data d' fee' shaFee checkFee askFee
      budget)
    (heap : reached H fee (prior.length + 3) + (H.charge 20 + fee) + (H.charge 1 + errorCost H 21) +
      budget + H.charge 24 + H.charge 24 ≤ H.room m)
    (entry : Called k t) (mem : t.mem = m) :
    Served p lib (Final k (decide (Hash160.hash160 redeem.data = digest) &&
      passes (keyHashAnswer flags ctx .base inner sig.data pub.data))) t := by
  have size : (prior ++ [sig, pub]).length = prior.length + 2 := by simp
  have one := seq.bounds sig (by simp)
  have two := seq.bounds pub (by simp)
  have eq : prior ++ [sig, pub, redeem] = (prior ++ [sig, pub]) ++ [redeem] := by simp
  rw [eq] at seq
  refine h.through seq (by omega) (by omega) (lock ▸ Spend.keyHashParses width)
    (by rw [size]; change reached H fee (prior.length + 3) ≤ _; omega)
    (fun u data cap list saved at_ => ?_) entry mem
  rw [size] at at_
  have items : (prior ++ [sig, pub]).map Token.data =
      prior.map Token.data ++ [sig.data, pub.data] := by simp
  rw [items, lock] at at_
  rw [lock] at s
  exact keyHash_run (v := { v with list := list, limit := 4, separator := 0, saved := saved })
    (by rw [List.length_map]; exact at_) h.runtime width helper s ⟨rfl, rfl, rfl⟩
    rfl h.clean (by rw [List.length_map]; exact few) ⟨two.2, one.2⟩ heap

end BtcLean.Impl.ISA.X86.PayToHash
