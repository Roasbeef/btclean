import BtcLean.Impl.ISA.Spend.KeyScriptToken
import BtcLean.Impl.ISA.X86.PayToHashLock

/-!
  # The redeem scripts of P2SH spends on x86-64

  Checked claims:
  * `<key> OP_CHECKSIG` and a key-hash script run to the return of Execute.
  * Execute returns nil exactly when the script leaves a true item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

set_option maxRecDepth 32768

open BtcLean.Script (SpendContext Token payToPubKeyHashScript)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (KeyScript checkSigAnswer keyHashAnswer passes)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.SigParse (Args)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {k : Site}
  {c : Execute.Cursor} {t : State} {v w : View} {first : Memory}
  {cost d fee d' fee' shaFee checkFee askFee budget : Nat} {xs old : List (List UInt8)}
  {digest sig key script : List UInt8} {data cap : Word} {flags : Script.Flags}
  {ctx : SpendContext} {push : Token}

/-- What a signature check in the redeem script `script` needs. -/
structure Signer (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (first : Memory) (k : Site) (w : View) (flags : Script.Flags) (ctx : SpendContext)
    (script sig : List UInt8) (d fee shaFee checkFee askFee budget : Nat) : Prop where
  /-- The library routines. -/
  calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I first
  /-- The code and the constants. -/
  image : OpCheckSig.Image p I first
  /-- The stack is deep enough. -/
  deep : 2400 + d ≤ k.depth
  /-- The transaction and the flags. -/
  signs : Signs p H I k.vm flags ctx first
  /-- The fields of the engine at the start. -/
  before : Holds first k.vm w.fixed
  /-- What the check takes from the heap. -/
  cost : ∀ q cur heap, q.vm = k.vm → cur.sep = 0 → body heap (k.vm + 8) = ctx.tx.body →
    OpCheckSig.opcodeCost H fee shaFee checkFee askFee q cur script sig heap ≤ budget

/-- OP_CHECKSIG in the redeem script. -/
theorem Here.check (h : Here p H I first k c (xs ++ [sig, key]) old v cost t)
    (r : Runtime p lib H I first k d fee)
    (s : Signer p lib H I first k w flags ctx c.bytes sig d' fee' shaFee checkFee askFee budget)
    (same : w.flags = v.flags ∧ w.tx = v.tx ∧ w.input = v.input) (sep : v.separator = 0)
    (index : c.index = 2) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]? = some 172)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520) (heap : cost + budget ≤ H.room first) :
    Served p lib (fun u => match checkSigAnswer flags ctx .base c.bytes sig key with
      | .ok bit => Gone p H I first k
          { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
          (xs ++ [Bool.item bit]) old v (cost + budget) u
      | .error _ => Final k false u) t := by
  obtain ⟨J, ready, st⟩ := h
  have room := st.moved.grown.room
  refine (check_step ready st.on s.calls r.steady s.image st.moved.more st.moved.same r.guard
    s.deep bound charge few (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans op))
    r.canonical (s.signs.over st.moved s.before st.fixed same) index (st.third index sep) short
    s.cost (by omega)).mono fun u post => ?_
  split at post <;> rename_i eq <;> rw [eq]
  · exact st.went post ⟨rfl, rfl, rfl, rfl⟩
  exact post

/-- The answer of the last signature check reaches the caller. -/
theorem finish (r : Runtime p lib H I first k d fee) (index : c.index = 2)
    (done : c.pos = c.bytes.length) (bound : c.bytes.length ≤ 10000) (few : xs.length < 1000)
    (clean : v.flags.getLsbD 5 = false)
    (heap : cost + H.charge 24 + H.charge 24 ≤ H.room first)
    {answer : Except Script.ScriptError Bool}
    (h : match answer with
      | .ok bit => Gone p H I first k c (xs ++ [Bool.item bit]) old v cost t
      | .error _ => Final k false t) : Served p lib (Final k (passes answer)) t := by
  have deep := r.deep
  cases answer with
  | error _ => exact .done h
  | ok bit =>
    exact third_change h r.image r.calls r.guard (by omega) r.canonical index done (by omega) few
      clean heap

/-- P2SH around `<key> OP_CHECKSIG`: the redeem script runs, and Execute
returns. -/
theorem key_run (h : Here p H I first k ⟨data, cap, 2, script, 0, xs.length + 1, 0, 0⟩
      (xs ++ [sig]) old v cost t) (r : Runtime p lib H I first k d fee)
    (lock : KeyScript script push)
    (s : Signer p lib H I first k w flags ctx script sig d' fee' shaFee checkFee askFee budget)
    (same : w.flags = v.flags ∧ w.tx = v.tx ∧ w.input = v.input) (sep : v.separator = 0)
    (clean : v.flags.getLsbD 5 = false) (bound : script.length ≤ 10000) (few : xs.length < 998)
    (short : sig.length ≤ 520)
    (heap : cost + budget + H.charge 24 + H.charge 24 ≤ H.room first) :
    Served p lib (Final k (passes (checkSigAnswer flags ctx .base script sig push.data))) t := by
  have total := lock.size
  obtain ⟨tail, eq, read⟩ := lock.read
  have suffix := (Token.read_consumes read).2.2.1
  rw [← eq] at suffix
  have more : push.byteSize < script.length := by omega
  have last : script[push.byteSize]? = some 172 := by
    have := congrArg (·[0]?) suffix
    simpa using this.symm
  refine .block (h.push (token := push) (rest := [0xac]) (by simp; omega) bound
    ⟨by dsimp only; omega, by subst eq; exact read⟩ lock.kind lock.2.2.2) fun u g => ?_
  rw [Nat.zero_add] at g
  refine .block (g.next (by simp) (by simp; omega) bound more (by
    dsimp only
    rw [← suffix]
    exact (Spend.parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, Spend.parses_nil⟩)) fun u h => ?_
  rw [List.append_assoc] at h
  refine (h.check r s same sep rfl bound (by simp) (by omega) last ⟨lock.2.2.2, short⟩
    (by omega)).bind fun u post => ?_
  change Served p lib _ u
  exact finish r (c := ⟨data, cap, 2, script, push.byteSize + 1, xs.length + 1, 1, 1⟩) rfl total
    bound (by omega) clean heap post

/-- P2SH around a key-hash script: the redeem script runs, and Execute
returns. -/
theorem keyHash_run (h : Here p H I first k
      ⟨data, cap, 2, payToPubKeyHashScript digest, 0, xs.length + 2, 0, 0⟩ (xs ++ [sig, key]) old v
      cost t) (r : Runtime p lib H I first k d fee) (size : digest.length = 20)
    (helper : Linked p I first (btcdAMD64DupNBase, btcdAMD64DupN))
    (s : Signer p lib H I first k w flags ctx (payToPubKeyHashScript digest) sig d' fee' shaFee
      checkFee askFee budget)
    (same : w.flags = v.flags ∧ w.tx = v.tx ∧ w.input = v.input) (sep : v.separator = 0)
    (clean : v.flags.getLsbD 5 = false) (few : xs.length < 996)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520)
    (heap : cost + (H.charge 20 + fee) + (H.charge 1 + errorCost H 21) + budget + H.charge 24 +
      H.charge 24 ≤ H.room first) :
    Served p lib (Final k (passes (keyHashAnswer flags ctx .base digest sig key))) t := by
  have length := Spend.keyHashLength size
  have code := Spend.keyHashEncoding size
  have read := Token.read_pushEncoding (data := digest) (by omega) [136, 172]
  rw [size] at read
  have parse5 : Spend.Parses [172] :=
    (Spend.parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, Spend.parses_nil⟩
  have parse4 : Spend.Parses [136, 172] :=
    (Spend.parses_cons _ _).mpr ⟨⟨136, []⟩, [172], rfl, parse5⟩
  have parse3 : Spend.Parses (20 :: (digest ++ [136, 172])) :=
    (Spend.parses_cons _ _).mpr ⟨_, _, read, parse4⟩
  have parse2 : Spend.Parses (169 :: 20 :: (digest ++ [136, 172])) :=
    (Spend.parses_cons _ _).mpr ⟨⟨169, []⟩, _, rfl, parse3⟩
  have bound : (payToPubKeyHashScript digest).length ≤ 10000 := by omega
  have at4 : (payToPubKeyHashScript digest).drop 23 = [136, 172] := by rw [code]; simp [size]
  have at5 : (payToPubKeyHashScript digest).drop 24 = [172] := by
    rw [show 24 = 23 + 1 from rfl, ← List.drop_drop, at4]
    rfl
  have op4 : (payToPubKeyHashScript digest)[23]? = some 136 := by rw [code]; simp [size]
  have op5 : (payToPubKeyHashScript digest)[24]? = some 172 := by rw [code]; simp [size]
  have drop1 : (payToPubKeyHashScript digest).drop 1 = 169 :: 20 :: (digest ++ [136, 172]) := by
    rw [code]
    rfl
  have drop2 : (payToPubKeyHashScript digest).drop 2 = 20 :: (digest ++ [136, 172]) := by
    rw [code]
    rfl
  have split (one two : List UInt8) : xs ++ [one, two] = (xs ++ [one]) ++ [two] := by simp
  rw [split] at h
  refine .block (h.dup r helper bound (by simp) (by simp; omega) (by rw [code]; rfl)) fun u g => ?_
  refine .block (g.next (by simp) (by simp; omega) bound (by dsimp only; omega) (by
    dsimp only
    rw [drop1]
    exact parse2)) fun u h => ?_
  rw [show xs ++ [sig] ++ [key, key] = (xs ++ [sig, key]) ++ [key] by simp] at h
  refine (h.hash r bound (by simp) (by simp; omega) (by rw [code]; rfl) (by omega)).bind
    fun u g => ?_
  change Served p lib _ u
  refine .block (g.next (by simp) (by simp; omega) bound (by dsimp only; omega) (by
    dsimp only
    rw [drop2]
    exact parse3)) fun u h => ?_
  refine .block (h.push (token := ⟨20, digest⟩) (rest := [136, 172]) (by simp; omega) bound
    ⟨by dsimp only; omega, by simp only [code]; exact read⟩ (.inl (by change 1 ≤ 20 ∧ 20 ≤ 78; decide))
    (by simp [size])) fun u g => ?_
  have pos : 0 + 1 + 1 + (⟨20, digest⟩ : Token).byteSize = 23 := by
    simp [Token.byteSize, Token.lengthFieldSize, size]
  simp only [pos] at g
  refine .block (g.next (by simp) (by simp; omega) bound (by dsimp only; omega) (by
    dsimp only
    rw [at4]
    exact parse4)) fun u h => ?_
  rw [show xs ++ [sig, key] ++ [Hash160.hash160 key] ++ [digest] =
    (xs ++ [sig, key]) ++ [Hash160.hash160 key, digest] by simp] at h
  refine (h.verify r bound (by simp) (by simp; omega) op4 (by omega)).bind fun u post => ?_
  change Served p lib _ u
  by_cases eq : Hash160.hash160 key = digest
  · rw [keyHashAnswer, ite_eq_left eq]
    rw [ite_eq_left (beq_iff_eq.mpr eq.symm)] at post
    refine .block (post.next (by simp) (by simp; omega) bound (by dsimp only; omega) (by
      dsimp only
      rw [at5]
      exact parse5)) fun u h => ?_
    refine (h.check r s same sep rfl bound (by simp) (by omega) op5 short (by omega)).bind
      fun u post => ?_
    change Served p lib _ u
    exact finish r (c := ⟨data, cap, 2, payToPubKeyHashScript digest, 25, xs.length + 1, 4, 4⟩) rfl
      length.symm bound (by omega) clean heap post
  · rw [keyHashAnswer, ite_eq_right eq]
    rw [ite_eq_right (fun same => eq (beq_iff_eq.mp same).symm)] at post
    exact .done post

end BtcLean.Impl.ISA.X86.PayToHash
