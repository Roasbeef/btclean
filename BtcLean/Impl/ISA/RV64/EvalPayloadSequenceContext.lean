import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSetup
import BtcLean.Impl.ISA.RV64.EvalCopySite

/-!
  # RV64 data push inputs for either base script

  Growth and return need the same caller resources whether the
  main stack starts empty or contains unlocking items.

  Checked claims:
  * An empty-stack setup also supplies the common inputs.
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

/-- The growth and return paths share the same script and helper inputs. -/
structure Context (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (bias fn sp guard canary data stop : Word) (program : List UInt8) : Prop where
  /-- The program representation describes the original script. -/
  prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop program
  /-- The reader can access its linked instructions and the supplied data. -/
  env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data program.length
  /-- The caller reserves both interpreter and helper frames. -/
  copy : Eval.Copy.Site p live m r (bias + coreRV64EvalScriptBase) sp guard canary
  /-- The maximum allocation size survives the reader and helper calls. -/
  maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
    coreRV64VectorMax.size
  /-- The size factors and limit are mapped outside the stack object. -/
  tables : AppendTables p live m (bias + coreRV64EvalScriptBase) sp r
  /-- Every original byte is readable. -/
  readable : Span p.readable data program.length
  /-- The full script is within the base size limit. -/
  small : program.length ≤ 10000
  /-- The interpreter does not impose minimal data encoding. -/
  off : r 12 &&& 64 = 0
  /-- No publication clobbers script bytes. -/
  away : DisjointRead (r 10) 24 data program.length
  /-- A multibyte payload uses the resolved library import. -/
  loader : ∀ token ∈ Script.Token.readAll program, AppendLibrary p live bias fn sp r m
    token.data.length

/-- Starting empty supplies all resources for later insertions. -/
theorem Setup.context (h : Setup p live m r bias fn sp guard canary data stop program) :
    Context p live m r bias fn sp guard canary data stop program :=
  ⟨h.prog, h.env, h.copy.site, h.maximum, h.tables, h.readable, h.small, h.off,
    h.away, h.loader⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
