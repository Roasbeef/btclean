import BtcLean.Impl.ISA.RV64.LoopExecute
import BtcLean.Impl.ISA.RV64.LoopNeeds
import BtcLean.Impl.ISA.RV64.LoopOutput
import BtcLean.Impl.ISA.RV64.SignatureRuns

/-!
  # Every script of an input meets the premises of Step on RV64

  Checked claims:
  * The premises for a whole input give the premises of Step for each script of
    at most 10000 bytes, in the first list of scripts and in a new list.
  * They also give the premises for the end of a script and for a P2SH input.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (TimeGiven ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion SpendContext)

/-- The transaction of the signature opcodes serves the timelock opcodes. -/
theorem CheckGiven.times {p : Permissions} {S V E : Service} {spend : SpendContext} {vm : Word}
    {index : Nat} {I : Word → Prop} {m : Memory} (h : CheckGiven p S V E spend vm index I m)
    (read : Span p.readable vm 440) :
    TimeGiven p I spend (spend.signatureChecker none none) vm m where
  tx := h.tx
  lined := h.lined
  body := h.body
  held := ⟨(read.field 72 8 (by decide)).1, fun o lt =>
    ⟨(read.field 72 8 (by decide)).2 o lt, h.own.1.2 o lt⟩⟩
  index := by
    have count : vm + 8 + 8 = vm + 16 := BitVec.add_assoc ..
    rw [h.index.2.1, ← count]
    exact ⟨h.index.1, h.index.2.2⟩
  checks := ⟨rfl, rfl⟩

namespace Loop

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {mark : Word} {depth cost inner e sum : Nat}

/-- Each record of an aligned list is aligned. -/
theorem entry_lined {table : Word} (h : table.toNat % 8 = 0) (i : Nat) :
    (table + word (24 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- A smaller script needs a smaller budget. -/
theorem LoopFees.shorter {H : GoHeap} {len less fee grow : Nat}
    (h : LoopFees H len 0 cost inner fee) (le : less ≤ len) : LoopFees H less grow cost inner fee :=
  ⟨h.number, h.hash, h.message, fun n k few more wide small =>
    (h.conditions n k (few.trans le) more wide small).trans (by omega), h.verify⟩

/-- The fixed values without a goroutine. -/
def idle (j : Job) (I : Word → Prop) (m : Memory) : Handler.Ground :=
  ⟨j.p, j.H, 0, I, m, j.pl.vm, j.pl.main, j.pl.rows⟩

namespace LoopNeeds

/-- The premises of Step for a script of at most 10000 bytes under the legacy rules or
under the rules of SegWit. The main stack can be in any table. -/
theorem follows (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    {version : SigVersion} (ecdsa : version ≠ .tapscript)
    (W : version = .witnessV0 → ProgramNeeds (j.core.plain inner) lib V E spend e sum)
    {table text main : Word} {count i cap rows : Nat} {script : List UInt8}
    (small : script.length ≤ 10000) (few : count < 2 ^ 63) (lined : table.toNat % 8 = 0) :
    StepNeeds (j.next { j.ctx with script := script, sigVersion := version }
      { j.pl with table := table, count := count, index := i, text := text, cap := cap,
                  main := main, rows := rows }) lib := by
  have deep := N.deep
  let job : Job := j.next { j.ctx with script := script, sigVersion := version }
    { j.pl with table := table, count := count, index := i, text := text, cap := cap, main := main,
                rows := rows }
  let k : Job := job.core
  have checker : j.ctx.checker = spend.signatureChecker none none := N.signatures.checker
  have M : OpcodeNeeds k lib spend depth cost inner := {
    image := fun I m extra => (N.given I m extra).image
    calls := N.calls
    times := fun I m extra => by
      have := (N.given I m extra).checks.times N.engine.1
      rwa [← checker] at this
    write := N.engine.2
    data := N.data
    fees := N.fees.shorter small
    deep := by
      change 1064 ≤ j.need - 176 ∧ 304 + depth ≤ j.need - 176
      omega }
  have signatures : SignatureNeeds (k.plain inner) lib S V E spend index e sum :=
    ⟨checker, N.signatures.known, N.signatures.deep, N.signatures.hash, N.signatures.calls,
      N.signatures.covers, N.signatures.single, N.signatures.operands, N.signatures.several⟩
  have runs := execute_every (M.ecdsa signatures ecdsa
    (fun yes => ⟨(W yes).segwit, (W yes).serves, (W yes).price⟩) small ⟨few, entry_lined lined i⟩)
    fun I m extra => (M.image I m extra).texts _ (by in_image)
  have same : (k.under 104).under 72 = job := by
    change ({ job with need := j.need - 176 + 104 + 72 } : Job)
      = _
    rw [show j.need - 176 + 104 + 72 = j.need by omega]
    rfl
  rw [same] at runs
  exact {
    code := fun I m extra => LoopImage.step (G := idle j I m) (N.given I m extra).image
    box := fun v m extra => LoopImage.box (G := ground job v m) (N.given _ _ extra).image N.calls
    runs := runs
    deep := by change 104 ≤ j.need; omega
    few := few }

/-- The premises of Step for a script of at most 10000 bytes. -/
theorem steps (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    {table text : Word} {count i cap : Nat} {script : List UInt8} (small : script.length ≤ 10000)
    (few : count < 2 ^ 63) (lined : table.toNat % 8 = 0) :
    StepNeeds (j.relist table count i text cap script) lib :=
  N.follows (version := j.ctx.sigVersion) (by rw [N.rules.1]; decide)
    (fun yes => absurd (N.rules.1.symm.trans yes) (by decide)) small few lined

/-- The premises of Step for a script of the first list. -/
theorem listed (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    {i : Nat} (lt : i < j.pl.count) : StepNeeds (Job.at_ j scripts i) lib :=
  N.steps (N.sizes i lt).1 (N.list.1.trans (by decide)) N.list.2

/-- The premises of Step for a redeem script. -/
theorem redeemed (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    {arr : Word} {x : Item} (lined : arr.toNat % 8 = 0) (small : x.bytes.length ≤ 520) :
    StepNeeds (Job.redeem (Job.at_ j scripts 1) arr x) lib :=
  N.steps (small.trans (by decide)) (by decide) lined

/-- The premises for the end of a script. -/
theorem turns (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum) :
    TurnNeeds j lib scripts where
  code := fun I m extra => LoopImage.step (G := idle j I m) (N.given I m extra).image
  loop := fun I m extra => (N.given I m extra).image.texts _ (by in_image)
  clear := fun I m extra =>
    LoopImage.clear (G := idle j I m) (N.given I m extra).image N.calls
  box := fun v m extra => LoopImage.box (G := ground j v m) (N.given _ _ extra).image N.calls
  deep := by have := N.deep; omega
  few := N.list.1
  version := fun I m extra => (N.given I m extra).version.2
  entry := fun I m extra i lt _ => (N.given I m extra).entry i lt
  parsed := fun i lt _ => (N.sizes i lt).2
  base := N.rules

/-- The code for the check of the final stack. -/
theorem checked (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (v : Visit) (m : Memory) (extra : j.extra v.I m) : CheckCode (ground j v m) lib :=
  LoopImage.check (G := ground j v m) (N.given _ _ extra).image N.calls N.engine.2

/-- The code of Execute. -/
theorem entered (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (I : Word → Prop) (m : Memory) (extra : j.extra I m) :
    Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute) :=
  (N.given I m extra).image.texts _ (by in_image)

/-- The premises for a P2SH input. -/
theorem hashed (N : LoopNeeds j lib S V E spend index scripts 1 depth cost inner e sum)
    (two : j.pl.count = 2) (empty : ∃ e, evalList j.ctx [(scripts 1).1] [] = .error e) :
    HashNeeds j lib scripts where
  two := two
  marked := fun I m extra => (N.given I m extra).marked.2
  check := N.checked
  save := fun I m extra =>
    LoopImage.save (G := idle j I m) (N.given I m extra).image N.calls
  redeem := fun v m extra =>
    LoopImage.redeem (G := ground j v m) (N.given _ _ extra).image N.calls N.data
  pay := fun n small => (N.fees.message n small).trans (by
    have := N.fees.verify 0 (by decide)
    omega)
  deep := by have := N.deep; omega
  empty := empty

end LoopNeeds

end Loop

end BtcLean.Impl.ISA.RV64
