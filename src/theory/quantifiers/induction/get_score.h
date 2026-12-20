#include "cvc5_private.h"

#ifndef CVC5__THEORY__QUANTIFIERS__INDUCTION__GET_SCORE_H
#define CVC5__THEORY__QUANTIFIERS__INDUCTION__GET_SCORE_H

#include <iosfwd>

#include "expr/node.h"
#include "theory/quantifiers/induction/e_match.h"
#include "theory/quantifiers_engine.h"
#include "theory/theory_model.h"

namespace cvc5::internal::theory::quantifiers::induction {

class GetScore
{
 private:
  using EqualityEngine = eq::EqualityEngine;

 public:
  struct Score
  {
    uint64_t d_confirmedSubstitutions;
    uint64_t d_untrustedCounterexamples;
    uint64_t d_trustedCounterexamples;
    uint64_t d_skippedSubstitutions;
    uint64_t d_confirmedEquivalenceClasses;
    uint64_t d_detectedByEntailmentCheck;
    uint64_t d_detectedByEMatch;
  };
  Score getScoreInternal(TNode conjecture,
                         const TermRegistry& termRegistry,
                         EqualityEngine* equalityEngine);

 private:
  class SimpleCandidateCallback : public CandidateCallback
  {
   public:
    bool consider(TNode) override;
  };
  class ActiveCandidateCallback : public CandidateCallback
  {
   public:
    bool consider(TNode) override;
  };
};

std::ostream& operator<<(std::ostream& out, const GetScore::Score& score);

}  // namespace cvc5::internal::theory::quantifiers::induction

#endif /* CVC5__THEORY__QUANTIFIERS__INDUCTION__GET_SCORE_H */
